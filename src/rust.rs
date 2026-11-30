//! The recovered types as Rust source.
//!
//! Structs are `#[repr(C)]` with every placed field at its recovered offset,
//! held there by byte padding over unknown spans and checked by an `offset_of!`
//! assertion per field, so the file only compiles if the layout matches.
//! Primitive guesses become their type; everything else stays bytes, with the
//! guess in a comment, since std's own layouts carry no guarantee. Enums keep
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

pub fn render(types: &[Type], source: &str) -> String {
   let mut out = format!(
      "//! Types recovered by structscan from `{source}`.\n//!\n//! Offsets are read from \
       the binary's code. Sizes are lower bounds: nothing past the last placed\n//! field is \
       known. `_unknown_*` spans are bytes no recovered field covers, padding or\n//! fields the \
       derives skip. Integer signedness and the types in comments are guesses.\n\n\
       #![allow(non_camel_case_types, non_snake_case, dead_code, clippy::all)]\n\n"
   );
   let mut seen = HashMap::<String, usize>::new();
   let (mut structs, mut enums, mut skipped) = (0, 0, 0);
   for ty in types {
      if ty.name.starts_with("enum{") {
         skipped += 1;
         continue;
      }
      let count = seen.entry(ty.name.clone()).or_default();
      *count += 1;
      let name = match (type_ident(&ty.name), *count) {
         (name, 1) => name,
         (name, n) => format!("{name}_{n}"),
      };
      let done = match ty.kind {
         Kind::Struct => strukt(&mut out, ty, &name),
         Kind::Enum => enumeration(&mut out, ty, &name),
      };
      match (done, ty.kind) {
         (false, _) => skipped += 1,
         (true, Kind::Struct) => structs += 1,
         (true, Kind::Enum) => enums += 1,
      }
   }
   let _ = writeln!(
      out,
      "// {structs} structs, {enums} enums; {skipped} types with no placed field or no name are \
       only in the JSON output."
   );
   out
}

fn header(out: &mut String, ty: &Type) {
   let sources = ty.sources.iter().map(|s| format!("{s:?}").to_lowercase()).collect::<Vec<_>>();
   let funcs = ty.functions.iter().take(6).cloned().collect::<Vec<_>>().join(" ");
   let more = if ty.functions.len() > 6 { " ..." } else { "" };
   let _ = writeln!(out, "/// From {}. Functions: {funcs}{more}", sources.join(", "));
}

/// Writes a struct, or nothing when no field has an offset.
fn strukt(out: &mut String, ty: &Type, name: &str) -> bool {
   let mut placed = ty.fields.iter().filter(|f| f.offset.is_some()).collect::<Vec<&Field>>();
   if placed.is_empty() {
      return false;
   }
   placed.sort_by_key(|f| f.offset);
   header(out, ty);
   let unplaced = ty
      .fields
      .iter()
      .filter(|f| f.offset.is_none())
      .map(|f| f.name.as_str())
      .collect::<Vec<_>>();
   if !unplaced.is_empty() {
      let _ = writeln!(out, "/// Also has, at unknown offsets: {}.", unplaced.join(", "));
   }
   let _ = writeln!(out, "#[repr(C)]\npub struct {name} {{");
   let mut body = String::new();
   let mut asserts = Vec::new();
   let mut used = HashMap::<String, usize>::new();
   let mut cursor = 0;
   for f in placed {
      let off = f.offset.unwrap_or_default();
      let what = describe(f);
      if off < cursor {
         let _ = writeln!(body, "   // +{off:#x} {}: {what} (overlaps the field before)", f.name);
         continue;
      }
      if off > cursor {
         let _ = writeln!(body, "   pub _unknown_{cursor:x}: [u8; {}],", off - cursor);
      }
      let mut ident = field_ident(&f.name);
      let n = used.entry(ident.clone()).or_default();
      *n += 1;
      if *n > 1 {
         ident = format!("{ident}_{n}");
      }
      // Only the last field has neither a size nor a next offset to bound it.
      let size = f.size.or(f.max_size).unwrap_or(1);
      let bound = match (f.size, f.max_size) {
         (Some(_), _) => String::new(),
         (None, Some(most)) => format!(", up to {most} bytes"),
         (None, None) => ", size unknown: 1 byte is a lower bound".to_owned(),
      };
      let _ = writeln!(body, "   /// +{off:#x} {what}{bound}\n   pub {ident}: {},", rust_type(f, off, size));
      asserts.push((ident, off));
      cursor = off + size;
   }
   out.push_str(&body);
   out.push_str("}\n");
   for (ident, off) in asserts {
      let _ = writeln!(out, "const _: () = assert!(core::mem::offset_of!({name}, {ident}) == {off:#x});");
   }
   out.push('\n');
   true
}

fn enumeration(out: &mut String, ty: &Type, name: &str) -> bool {
   if ty.variants.is_empty() {
      return false;
   }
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
   true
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

/// A primitive when the guess is one of `size` bytes aligned at `off`, bytes
/// otherwise.
fn rust_type(f: &Field, off: usize, size: usize) -> String {
   let prim = match (f.ty.as_deref(), f.size) {
      (Some("bool"), Some(1)) => Some("bool"),
      (Some("u8/i8"), Some(1)) => Some("u8"),
      (Some("u16/i16"), Some(2)) => Some("u16"),
      (Some("u32/i32"), Some(4)) => Some("u32"),
      (Some("u64/i64"), Some(8)) => Some("u64"),
      (Some("f32"), Some(4)) => Some("f32"),
      (Some("f64"), Some(8)) => Some("f64"),
      _ => None,
   };
   match prim {
      Some(prim) if off % size == 0 => prim.to_owned(),
      _ => format!("[u8; {size}]"),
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
