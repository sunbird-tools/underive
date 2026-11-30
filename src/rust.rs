//! The recovered types as Rust source.
//!
//! Structs are `#[repr(C)]` with every placed field at its recovered offset,
//! held there by byte padding over unknown spans and checked by an `offset_of!`
//! assertion per field, so the file only compiles if the layout matches.
//!
//! A field becomes a real type when the guess pins its layout: a primitive, a
//! `RawVec<T>`/`RawSlice<T>`/`RawPtr<T>` to a recovered struct, or a recovered
//! struct inline when its whole size is known and equals the field's. Anything
//! else stays bytes with the guess in a comment. Each shape is only used at an
//! offset aligned for it, so the assertions hold by construction. Enums keep
//! only their variants: Debug and serde say nothing of discriminants.

use std::{
   collections::HashMap,
   fmt::Write,
};

use crate::model::{
   Field,
   Kind,
   Type,
};

const KEYWORDS: &[&str] = &[
   "as", "async", "await", "break", "const", "continue", "dyn", "else", "enum", "extern", "false",
   "fn", "for", "gen", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
   "ref", "return", "static", "struct", "trait", "true", "type", "unsafe", "use", "where", "while",
   "abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof",
   "unsized", "virtual", "yield",
];

const PRELUDE: &str = "\
/// `Vec<T>` as this build lays it out: `String`'s Debug forwarder reads the pointer at +8 and the
/// length at +16. `Option<Vec<T>>` shares it, with a `cap` above `isize::MAX` for `None`.
#[repr(C)]
pub struct RawVec<T> {
   pub cap: usize,
   pub ptr: *const T,
   pub len: usize,
}

/// `Box<[T]>` or `&[T]`; an `Arc<[T]>`'s pointer sits 16 bytes before the elements.
#[repr(C)]
pub struct RawSlice<T> {
   pub ptr: *const T,
   pub len: usize,
}

/// `Box<T>`, `&T`, or `Option` of either (null for `None`); an `Arc<T>`'s pointer sits 16 bytes
/// before the `T`.
#[repr(transparent)]
pub struct RawPtr<T>(pub *const T);

";

/// How a field is written.
#[derive(Clone, Copy)]
enum Shape {
   Prim(&'static str, usize),
   Vec(usize),
   Slice(usize),
   Ptr(usize),
   Inline(usize),
   /// A `Vec` of elements of this size that no recovered type describes.
   ByteVec(usize),
   Bytes,
}

/// A struct's placed fields in offset order, with the bytes each takes.
struct Layout<'a> {
   slots: Vec<(usize, &'a Field, usize)>,
   /// Fields sharing an offset with one before them.
   overlaps: Vec<(usize, &'a Field)>,
   end: usize,
}

fn layout(ty: &Type) -> Layout<'_> {
   let mut placed = ty.fields.iter().filter(|f| f.offset.is_some()).collect::<Vec<&Field>>();
   placed.sort_by_key(|f| f.offset);
   let (mut slots, mut overlaps, mut end) = (Vec::new(), Vec::new(), 0);
   for f in placed {
      let off = f.offset.unwrap_or_default();
      if off < end {
         overlaps.push((off, f));
         continue;
      }
      // Only the last field has neither a size nor a next offset to bound it.
      let size = f.size.or(f.max_size).unwrap_or(1);
      slots.push((off, f, size));
      end = off + size;
   }
   Layout { slots, overlaps, end }
}

const fn align(shape: Shape, aligns: &[usize]) -> usize {
   match shape {
      Shape::Prim(_, size) => size,
      Shape::Vec(_) | Shape::Slice(_) | Shape::Ptr(_) | Shape::ByteVec(_) => 8,
      Shape::Inline(at) => aligns[at],
      Shape::Bytes => 1,
   }
}

pub fn render(types: &[Type], source: &str) -> String {
   // Identifiers, the helper types' names taken first.
   let mut seen = ["RawVec", "RawSlice", "RawPtr"]
      .map(|name| (name.to_owned(), 1_usize))
      .into_iter()
      .collect::<HashMap<String, usize>>();
   let idents = types
      .iter()
      .map(|ty| {
         let emitted = match ty.kind {
            Kind::Struct => ty.fields.iter().any(|f| f.offset.is_some()),
            Kind::Enum => !ty.variants.is_empty(),
         };
         if !emitted || ty.name.starts_with("enum{") {
            return None;
         }
         let count = seen.entry(type_ident(&ty.name)).or_default();
         *count += 1;
         Some(if *count == 1 { type_ident(&ty.name) } else { format!("{}_{count}", type_ident(&ty.name)) })
      })
      .collect::<Vec<Option<String>>>();
   let mut by_func = HashMap::<&str, usize>::new();
   for (at, ty) in types.iter().enumerate() {
      for func in &ty.functions {
         by_func.entry(func.as_str()).or_insert(at);
      }
   }
   let layouts = types.iter().map(layout).collect::<Vec<_>>();
   let is_struct = |at: usize| types[at].kind == Kind::Struct && idents[at].is_some();

   // Shapes without inlining, then each struct's alignment and whether its
   // whole size is known and fits what was placed.
   let target_of = |f: &Field| {
      let target = f.target.as_ref()?;
      by_func.get(target.function.as_str()).copied().filter(|&at| is_struct(at)).map(|at| (at, target.seq))
   };
   let plain = |f: &Field, off: usize, size: usize| -> Shape {
      if let Some(prim) = prim(f).filter(|&(_, width)| width == size && off.is_multiple_of(width)) {
         return Shape::Prim(prim.0, prim.1);
      }
      match target_of(f) {
         Some((at, true)) if size == 24 && off.is_multiple_of(8) => Shape::Vec(at),
         Some((at, true)) if size == 16 && off.is_multiple_of(8) => Shape::Slice(at),
         Some((at, false)) if size == 8 && off.is_multiple_of(8) && types[at].size.is_none_or(|n| n > 8) => {
            Shape::Ptr(at)
         },
         None if size == 24 && off.is_multiple_of(8) && f.elem_size.is_some() => {
            Shape::ByteVec(f.elem_size.unwrap_or_default())
         },
         _ => Shape::Bytes,
      }
   };
   let plain_shapes = layouts
      .iter()
      .map(|l| l.slots.iter().map(|&(off, f, size)| plain(f, off, size)).collect::<Vec<_>>())
      .collect::<Vec<_>>();
   let plain_align = plain_shapes
      .iter()
      .map(|shapes| shapes.iter().map(|&s| align(s, &[])).max().unwrap_or(1))
      .collect::<Vec<usize>>();
   let whole = |at: usize, align: usize| {
      types[at].size.filter(|&n| layouts[at].end <= n && n % align == 0)
   };
   // A struct of known whole size goes inline where a field is exactly that
   // big, unless it has inline fields itself, which rules out cycles.
   let inline = |at: usize, f: &Field, size: usize| {
      target_of(f)
         .filter(|&(target, seq)| !seq && target != at && whole(target, plain_align[target]) == Some(size))
         .map(|(target, _)| target)
   };
   let hosts = layouts
      .iter()
      .enumerate()
      .map(|(at, l)| l.slots.iter().any(|&(_, f, size)| inline(at, f, size).is_some()))
      .collect::<Vec<bool>>();
   let shapes = layouts
      .iter()
      .enumerate()
      .map(|(at, l)| {
         l.slots
            .iter()
            .zip(&plain_shapes[at])
            .map(|(&(_, f, size), &shape)| {
               match inline(at, f, size) {
                  Some(target) if !hosts[target] => Shape::Inline(target),
                  _ => shape,
               }
            })
            .collect::<Vec<_>>()
      })
      .collect::<Vec<_>>();

   let mut out = format!(
      "//! Types recovered by structscan from `{source}`.\n//!\n//! Offsets are read from \
       the binary's code. A struct's size is asserted where a loop over\n//! it gave the stride; \
       otherwise nothing past its last placed field is known.\n//! `_unknown_*` spans are bytes \
       no recovered field covers, padding or fields the\n//! derives skip. Integer signedness \
       and the types in comments are guesses.\n\n#![allow(non_camel_case_types, \
       non_snake_case, dead_code, clippy::all)]\n\n{PRELUDE}"
   );
   let (mut structs, mut enums, mut linked) = (0, 0, 0);
   for (at, ty) in types.iter().enumerate() {
      let Some(name) = &idents[at] else {
         continue;
      };
      if ty.kind == Kind::Enum {
         enumeration(&mut out, ty, name);
         enums += 1;
         continue;
      }
      structs += 1;
      header(&mut out, ty);
      let unplaced = ty.fields.iter().filter(|f| f.offset.is_none()).map(|f| f.name.as_str()).collect::<Vec<_>>();
      if !unplaced.is_empty() {
         let _ = writeln!(out, "/// Also has, at unknown offsets: {}.", unplaced.join(", "));
      }
      let _ = writeln!(out, "#[repr(C)]\npub struct {name} {{");
      let mut asserts = Vec::new();
      let mut used = HashMap::<String, usize>::new();
      let mut cursor = 0;
      let mut max_align = 1;
      for (&(off, f, size), &shape) in layouts[at].slots.iter().zip(&shapes[at]) {
         if off > cursor {
            let _ = writeln!(out, "   pub _unknown_{cursor:x}: [u8; {}],", off - cursor);
         }
         let mut ident = field_ident(&f.name);
         let n = used.entry(ident.clone()).or_default();
         *n += 1;
         if *n > 1 {
            ident = format!("{ident}_{n}");
         }
         let bound = match (f.size, f.max_size) {
            (Some(_), _) => String::new(),
            (None, Some(most)) => format!(", up to {most} bytes"),
            (None, None) => ", size unknown: 1 byte is a lower bound".to_owned(),
         };
         let target = |at: usize| idents[at].clone().unwrap_or_default();
         let rust = match shape {
            Shape::Prim(name, _) => name.to_owned(),
            Shape::Vec(t) => format!("RawVec<{}>", target(t)),
            Shape::Slice(t) => format!("RawSlice<{}>", target(t)),
            Shape::Ptr(t) => format!("RawPtr<{}>", target(t)),
            Shape::Inline(t) => target(t),
            Shape::ByteVec(each) => format!("RawVec<[u8; {each:#x}]>"),
            Shape::Bytes => format!("[u8; {size}]"),
         };
         linked += usize::from(matches!(shape, Shape::Vec(_) | Shape::Slice(_) | Shape::Ptr(_) | Shape::Inline(_)));
         max_align = max_align.max(align(shape, &plain_align));
         let _ = writeln!(out, "   /// +{off:#x} {}{bound}\n   pub {ident}: {rust},", describe(f));
         asserts.push((ident, off));
         cursor = off + size;
      }
      for (off, f) in &layouts[at].overlaps {
         let _ = writeln!(out, "   // +{off:#x} {}: {} (overlaps the field before)", f.name, describe(f));
      }
      let size = whole(at, max_align);
      if let Some(size) = size.filter(|&n| n > cursor) {
         let _ = writeln!(out, "   pub _unknown_{cursor:x}: [u8; {}],", size - cursor);
      }
      out.push_str("}\n");
      for (ident, off) in asserts {
         let _ = writeln!(out, "const _: () = assert!(core::mem::offset_of!({name}, {ident}) == {off:#x});");
      }
      if let Some(size) = size {
         let _ = writeln!(out, "const _: () = assert!(core::mem::size_of::<{name}>() == {size:#x});");
      }
      out.push('\n');
   }
   let _ = writeln!(
      out,
      "// {structs} structs ({linked} fields typed as other recovered structs), {enums} enums. \
       Types with no placed field or no name are only in the JSON output."
   );
   out
}

fn header(out: &mut String, ty: &Type) {
   let sources = ty.sources.iter().map(|s| format!("{s:?}").to_lowercase()).collect::<Vec<_>>();
   let funcs = ty.functions.iter().take(6).cloned().collect::<Vec<_>>().join(" ");
   let more = if ty.functions.len() > 6 { " ..." } else { "" };
   let _ = writeln!(out, "/// From {}. Functions: {funcs}{more}", sources.join(", "));
}

fn enumeration(out: &mut String, ty: &Type, name: &str) {
   header(out, ty);
   let _ = writeln!(out, "/// Variants only: the discriminant and payload layout are not recovered.");
   let _ = writeln!(out, "pub enum {name} {{");
   let mut used = HashMap::<String, usize>::new();
   for v in &ty.variants {
      let mut ident = type_ident(&v.name);
      let n = used.entry(ident.clone()).or_default();
      *n += 1;
      if *n > 1 {
         ident = format!("{ident}_{n}");
      }
      if let Some(index) = v.index {
         let _ = writeln!(out, "   /// serde index {index}");
      }
      for f in &v.fields {
         let at = f.offset.map_or_else(|| "?".to_owned(), |o| format!("+{o:#x}"));
         let _ = writeln!(out, "   /// payload {at} {}: {}", f.name, describe(f));
      }
      let _ = writeln!(out, "   {ident},");
   }
   out.push_str("}\n\n");
}

/// The field's guess, wire name and sources, for a comment.
fn describe(f: &Field) -> String {
   let mut text = f.ty.clone().unwrap_or_else(|| "?".to_owned());
   if let Some(wire) = &f.wire {
      let _ = write!(text, ", serde \"{wire}\"");
   }
   let sources = f.sources.iter().map(|s| format!("{s:?}").to_lowercase()).collect::<Vec<_>>();
   let _ = write!(text, " [{}]", sources.join(", "));
   text
}

/// The primitive a guess names, with its width, when Debug saw that size.
fn prim(f: &Field) -> Option<(&'static str, usize)> {
   match (f.ty.as_deref()?, f.size?) {
      ("bool", 1) => Some(("bool", 1)),
      ("u8/i8", 1) => Some(("u8", 1)),
      ("u16/i16", 2) => Some(("u16", 2)),
      ("u32/i32", 4) => Some(("u32", 4)),
      ("u64/i64", 8) => Some(("u64", 8)),
      ("f32", 4) => Some(("f32", 4)),
      ("f64", 8) => Some(("f64", 8)),
      _ => None,
   }
}

fn type_ident(name: &str) -> String {
   if name == "Self" { "Self_".to_owned() } else { name.to_owned() }
}

fn field_ident(name: &str) -> String {
   let mut ident = name
      .chars()
      .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
      .collect::<String>();
   if ident.starts_with(|c: char| c.is_ascii_digit()) {
      ident.insert(0, '_');
   }
   if matches!(ident.as_str(), "self" | "super" | "crate" | "_") {
      ident.push('_');
   } else if KEYWORDS.contains(&ident.as_str()) {
      ident.insert_str(0, "r#");
   }
   ident
}
