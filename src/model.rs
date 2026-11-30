//! Types assembled from every function's [`Event`]s: copies deduplicated by
//! name and shape, serde's and Debug's views merged, field types resolved.

use std::collections::{
   BTreeMap,
   BTreeSet,
   HashMap,
   HashSet,
};

use std::cell::RefCell;

use phoenix_sigs::index::{
   Index,
   Op,
};
use serde::Serialize;

use crate::{
   flow::Val,
   leaf::{
      self,
      Access,
      Leaf,
      Leaves,
   },
   scan::{
   Base,
   DebugField,
   Event,
   Facts,
   Payload,
   Ptr,
},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Source {
   Serialize,
   Debug,
   Deserialize,
   /// The name came from a `--names` scan of another build whose struct has
   /// the same wire keys at the same offsets.
   Reference,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
   Struct,
   Enum,
}

#[derive(Clone, Debug, Serialize)]
pub struct Type {
   pub name:      String,
   pub kind:      Kind,
   pub sources:   BTreeSet<Source>,
   pub fields:    Vec<Field>,
   pub variants:  Vec<Variant>,
   pub gaps:      Vec<Gap>,
   /// The functions it was read from, as RVAs.
   pub functions: Vec<String>,
   /// `size_of`, from the stride of a loop serializing a sequence of it.
   #[serde(skip_serializing_if = "Option::is_none")]
   pub size:      Option<usize>,
}

/// The recovered type a field holds, points to, or holds a sequence of.
#[derive(Clone, Debug, Serialize)]
pub struct Target {
   pub name:     String,
   /// One of that type's functions, as an RVA, picking out its exact shape
   /// among types sharing the name.
   pub function: String,
   /// Reached through a loop over elements: a `Vec`, slice or other sequence.
   pub seq:      bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct Field {
   pub name:     String,
   /// serde's key when it differs from the Rust name Debug prints.
   #[serde(skip_serializing_if = "Option::is_none")]
   pub wire:     Option<String>,
   pub offset:   Option<usize>,
   /// From the Debug vtable, `size_of` the field.
   pub size:     Option<usize>,
   /// The next known offset minus this one, when the size is unknown.
   #[serde(skip_serializing_if = "Option::is_none")]
   pub max_size: Option<usize>,
   /// A guess: a recovered type's name, or `None`.
   pub ty:       Option<String>,
   /// The function standing for the field's type: its Debug `fmt`, or the
   /// serde field serializer. Equal ids mean equal types.
   #[serde(skip_serializing_if = "Option::is_none")]
   pub type_fn:  Option<String>,
   #[serde(skip_serializing_if = "Option::is_none")]
   pub target:   Option<Target>,
   /// For a sequence, each element's size, from the loop walking them.
   #[serde(skip_serializing_if = "Option::is_none")]
   pub elem_size: Option<usize>,
   pub sources:  BTreeSet<Source>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Variant {
   pub name:    String,
   /// serde's variant index.
   pub index:   Option<u64>,
   pub fields:  Vec<Field>,
   pub sources: BTreeSet<Source>,
}

/// Bytes between a field's known end and the next known offset, which no
/// recovered field covers: padding, or a field serde skips and Debug never saw.
#[derive(Clone, Debug, Serialize)]
pub struct Gap {
   pub start: usize,
   pub end:   usize,
}

/// One struct shape as a serializer writes it.
#[derive(Clone)]
struct SerStruct {
   name:   String,
   fields: Vec<SerField>,
   funcs:  Vec<usize>,
   /// Named from the `--names` reference, not this binary.
   borrowed: bool,
}

#[derive(Clone)]
struct SerField {
   key:    String,
   off:    Option<usize>,
   callee: Option<usize>,
}

/// One type as its Debug impl prints it.
#[derive(Clone)]
struct DbgType {
   /// The struct name, or `None` for an enum, whose name Debug never prints.
   name:     Option<String>,
   /// Each variant, or the one struct.
   variants: Vec<(String, Vec<DbgField>)>,
   funcs:    Vec<usize>,
}

#[derive(Clone)]
struct DbgField {
   name:   String,
   off:    Option<usize>,
   size:   Option<usize>,
   /// `fmt` of the field's own type, through `&T`'s forwarder.
   fmt:    usize,
   /// Debug saw the field through `&` and `fmt` is still `&T`'s, with `T`'s
   /// inlined: its size is a reference's, not the field's.
   by_ref: bool,
}

#[derive(Clone, Default)]
struct SerEnum {
   variants: BTreeMap<u64, (String, Vec<SerField>)>,
   funcs:    Vec<usize>,
}

const MAX_OFFSET: isize = 1 << 20;

fn offset(ptr: Option<Ptr>, this: Option<Base>) -> Option<usize> {
   let ptr = ptr?;
   (Some(ptr.base) == this && (0..MAX_OFFSET).contains(&ptr.off)).then_some(ptr.off as usize)
}

/// The base most of `ptrs` point into, `self`.
fn this(ptrs: impl Iterator<Item = Ptr>) -> Option<Base> {
   let mut counts = BTreeMap::<Base, usize>::new();
   for ptr in ptrs {
      *counts.entry(ptr.base).or_default() += 1;
   }
   counts.into_iter().max_by_key(|&(_, count)| count).map(|(base, _)| base)
}

/// A struct from another build's scan: its name and each wire key's offset.
pub type Reference = (String, Vec<(String, usize)>);

pub fn build(ix: &Index<'_>, facts: &[Facts], reference: &[Reference]) -> Vec<Type> {
   let rva = |at: usize| format!("{:#x}", at - ix.image.pdata.map_or(0, |(base, ..)| base));
   let mut ser_structs = Vec::new();
   let mut ser_enums = BTreeMap::<String, SerEnum>::new();
   let mut dbg = Vec::new();
   // Which serde type each function serializes, for nested field types.
   let mut ser_owner = HashMap::<usize, String>::new();
   let mut anon = Vec::new();
   let leaves = Leaves::new(ix);
   // Each deserialize table by type name, with the functions passing it.
   let mut de = BTreeMap::<(String, Vec<String>), Vec<usize>>::new();
   for fact in facts {
      for event in &fact.events {
         if let Event::DeTable { name, entries } = event {
            de.entry((name.clone(), entries.clone())).or_default().push(fact.func);
         }
      }
   }
   for fact in facts {
      read_serde(fact, &mut ser_structs, &mut anon, &mut ser_enums, &mut ser_owner);
      dbg.extend(read_debug(&leaves, fact));
   }
   // Sizes of types seen by value, for the fields Debug only saw through `&`.
   // Identical code folding can share one `fmt` between types of different
   // sizes, so a `fmt` seen with two sizes gives none.
   let mut sizes = HashMap::<usize, Option<usize>>::new();
   for d in &dbg {
      for f in d.variants.iter().flat_map(|v| &v.1) {
         if let Some(size) = f.size {
            let seen = sizes.entry(f.fmt).or_insert(Some(size));
            if *seen != Some(size) {
               *seen = None;
            }
         }
      }
   }
   let fmt_size = sizes
      .into_iter()
      .filter_map(|(fmt, size)| Some((fmt, size?)))
      .collect::<HashMap<usize, usize>>();

   let ser_key = |s: &SerStruct| {
      format!(
         "{}|{}",
         s.name,
         s.fields
            .iter()
            .map(|f| format!("{}@{:?}", f.key, f.off))
            .collect::<Vec<_>>()
            .join(",")
      )
   };
   let ser_structs = dedupe(ser_structs, ser_key);
   let mut ser_structs = ser_structs;
   adopt(anon, &mut ser_structs, &dbg, reference, &mut ser_owner);
   let ser_structs = dedupe(ser_structs, ser_key);
   let dbg = dedupe(dbg, |d| {
      format!(
         "{:?}|{}",
         d.name,
         d.variants
            .iter()
            .map(|(v, fields)| {
               format!(
                  "{v}({})",
                  fields
                     .iter()
                     .map(|f| format!("{}@{:?}/{:?}", f.name, f.off, f.size))
                     .collect::<Vec<_>>()
                     .join(",")
               )
            })
            .collect::<Vec<_>>()
            .join(";")
      )
   });

   // Debug enums take a serde enum's name when their variants match it.
   let enum_names = ser_enums
      .iter()
      .map(|(name, e)| (name.clone(), e.variants.values().map(|(v, _)| v.clone()).collect()))
      .collect::<Vec<(String, BTreeSet<String>)>>();
   let dbg_name = |d: &DbgType| -> String {
      if let Some(name) = &d.name {
         return name.clone();
      }
      let names = d.variants.iter().map(|(v, _)| v.clone()).collect::<BTreeSet<String>>();
      if let Some((name, _)) = enum_names.iter().find(|(_, set)| *set == names) {
         return name.clone();
      }
      let has = |a: &str, b: &str| names.len() == 2 && names.contains(a) && names.contains(b);
      if has("None", "Some") {
         "Option".to_owned()
      } else if has("Ok", "Err") {
         "Result".to_owned()
      } else if has("Borrowed", "Owned") {
         "Cow".to_owned()
      } else {
         format!("enum{{{}}}", names.into_iter().collect::<Vec<_>>().join("|"))
      }
   };
   let mut fmt_owner = HashMap::<usize, usize>::new();
   for (at, d) in dbg.iter().enumerate() {
      for &func in &d.funcs {
         fmt_owner.insert(func, at);
      }
   }
   let names = Names {
      base: ix.image.pdata.map_or(0, |(base, ..)| base),
      leaves: &leaves,
      fmt_size: &fmt_size,
      dbg: &dbg,
      fmt_owner: &fmt_owner,
      dbg_name: &dbg_name,
   };

   let reached = RefCell::new(HashMap::<usize, Option<Reached>>::new());
   // Element sizes by serializer, `None` once two disagree.
   let strides = RefCell::new(HashMap::<usize, Option<usize>>::new());
   // Named targets first, for every field serializer, so the loops they walk
   // show which calls open a sequence.
   let callees_all = ser_structs
      .iter()
      .flat_map(|s| s.fields.iter().filter_map(|f| f.callee))
      .chain(ser_enums.values().flat_map(|e| e.variants.values().flat_map(|v| v.1.iter().filter_map(|f| f.callee))))
      .collect::<HashSet<usize>>();
   let resolved = callees_all
      .iter()
      .filter_map(|&callee| Some((callee, serde_type(ix, callee, &ser_owner)?)))
      .collect::<HashMap<usize, Reached>>();
   let openers = seq_openers(ix, resolved.values());
   let reach = |callee: Option<usize>| -> Option<Reached> {
      let callee = callee?;
      if let Some(known) = reached.borrow().get(&callee) {
         return known.clone();
      }
      let found = resolved.get(&callee).cloned().or_else(|| {
         unnamed_seq(ix, callee, &openers).map(|stride| {
            Reached {
               name:   None,
               func:   None,
               seq:    true,
               stride: Some(stride),
               walk:   None,
            }
         })
      });
      if let Some((func, stride)) = found.as_ref().and_then(|r| Some((r.func?, r.stride?))) {
         let mut strides = strides.borrow_mut();
         let seen = strides.entry(func).or_insert(Some(stride));
         if *seen != Some(stride) {
            *seen = None;
         }
      }
      reached.borrow_mut().insert(callee, found.clone());
      found
   };
   let ser_type = |r: &Option<Reached>| {
      r.as_ref().map(|r| {
         match (&r.name, r.seq, r.stride) {
            (Some(name), true, _) => format!("[{name}]"),
            (Some(name), false, _) => name.clone(),
            (None, _, Some(stride)) => format!("[{stride:#x}-byte elements]"),
            (None, ..) => "[?]".to_owned(),
         }
      })
   };
   let ser_target = |r: &Option<Reached>| {
      r.as_ref().and_then(|r| {
         Some(Target {
            name:     r.name.clone()?,
            function: rva(r.func?),
            seq:      r.seq,
         })
      })
   };
   let ser_elem = |r: &Option<Reached>| r.as_ref().filter(|r| r.seq).and_then(|r| r.stride);
   let mut types = Vec::new();
   let mut used_dbg = BTreeSet::new();
   for s in &ser_structs {
      let best = dbg
         .iter()
         .enumerate()
         .filter(|(_, d)| d.name.as_ref() == Some(&s.name))
         .filter_map(|(at, d)| {
            let fields = &d.variants[0].1;
            let (mut agree, mut placed) = (0, 0);
            for f in &s.fields {
               if let Some(other) = fields.iter().find(|df| f.off.is_some() && df.off == f.off) {
                  placed += 1;
                  agree += usize::from(other.name == f.key);
               }
            }
            // Names agree on most shared offsets, or every field sits where
            // the other has one, as with `rename_all`.
            let smaller = s.fields.len().min(fields.len());
            let larger = s.fields.len().max(fields.len());
            ((agree > 0 && agree * 2 >= smaller) || (placed > 1 && placed * 4 >= larger * 3))
               .then_some((at, agree * 2 + placed))
         })
         .max_by_key(|&(_, score)| score);
      let mut fields = Vec::new();
      let mut funcs = s.funcs.clone();
      let mut sources = BTreeSet::from([Source::Serialize]);
      if s.borrowed {
         sources.insert(Source::Reference);
      }
      if let Some((at, _)) = best {
         used_dbg.insert(at);
         sources.insert(Source::Debug);
         funcs.extend(&dbg[at].funcs);
         for f in &dbg[at].variants[0].1 {
            let wire = s.fields.iter().find(|sf| sf.off.is_some() && sf.off == f.off);
            let mut field = names.field(f, 0);
            if let Some(wire) = wire {
               field.sources.insert(Source::Serialize);
               if wire.key != f.name {
                  field.wire = Some(wire.key.clone());
               }
               let r = reach(wire.callee);
               if field.ty.is_none() {
                  field.ty = ser_type(&r);
               }
               if field.target.is_none() {
                  field.target = ser_target(&r);
               }
               if field.elem_size.is_none() {
                  field.elem_size = ser_elem(&r);
               }
            }
            fields.push(field);
         }
      }
      for f in &s.fields {
         if fields.iter().any(|field| field.offset.is_some() && field.offset == f.off) {
            continue;
         }
         let r = reach(f.callee);
         fields.push(Field {
            name:     f.key.clone(),
            wire:     None,
            offset:   f.off,
            size:     None,
            max_size: None,
            ty:       ser_type(&r),
            type_fn:  f.callee.map(|c| format!("ser:{}", rva(c))),
            target:   ser_target(&r),
            elem_size: ser_elem(&r),
            sources:  BTreeSet::from([Source::Serialize]),
         });
      }
      funcs.sort_unstable();
      funcs.dedup();
      types.push(finish(Type {
         name: s.name.clone(),
         kind: Kind::Struct,
         sources,
         fields,
         variants: Vec::new(),
         gaps: Vec::new(),
         functions: funcs.into_iter().map(rva).collect(),
         size: None,
      }));
   }

   let mut used_enum_names = BTreeSet::new();
   for (at, d) in dbg.iter().enumerate() {
      if used_dbg.contains(&at) {
         continue;
      }
      let name = dbg_name(d);
      let funcs = d.funcs.iter().copied().map(rva).collect();
      if d.name.is_some() {
         types.push(finish(Type {
            name,
            kind: Kind::Struct,
            sources: BTreeSet::from([Source::Debug]),
            fields: d.variants[0].1.iter().map(|f| names.field(f, 0)).collect(),
            variants: Vec::new(),
            gaps: Vec::new(),
            functions: funcs,
            size: None,
         }));
         continue;
      }
      let serde = ser_enums.get(&name);
      let mut sources = BTreeSet::from([Source::Debug]);
      if serde.is_some() {
         sources.insert(Source::Serialize);
         used_enum_names.insert(name.clone());
      }
      let variants = d
         .variants
         .iter()
         .map(|(v, fields)| {
            let index = serde.and_then(|e| {
               e.variants.iter().find(|(_, (sv, _))| sv == v).map(|(&index, _)| index)
            });
            let mut sources = BTreeSet::from([Source::Debug]);
            if index.is_some() {
               sources.insert(Source::Serialize);
            }
            Variant {
               name: v.clone(),
               index,
               fields: fields.iter().map(|f| names.field(f, 0)).collect(),
               sources,
            }
         })
         .collect();
      types.push(Type {
         name,
         kind: Kind::Enum,
         sources,
         fields: Vec::new(),
         variants,
         gaps: Vec::new(),
         functions: funcs,
         size: None,
      });
   }
   for (name, e) in &ser_enums {
      if used_enum_names.contains(name) {
         continue;
      }
      types.push(Type {
         name:      name.clone(),
         kind:      Kind::Enum,
         sources:   BTreeSet::from([Source::Serialize]),
         fields:    Vec::new(),
         variants:  e
            .variants
            .iter()
            .map(|(&index, (v, fields))| {
               Variant {
                  name:    v.clone(),
                  index:   Some(index),
                  fields:  fields
                     .iter()
                     .map(|f| {
                        let r = reach(f.callee);
                        Field {
                           name:     f.key.clone(),
                           wire:     None,
                           offset:   f.off,
                           size:     None,
                           max_size: None,
                           ty:       ser_type(&r),
                           type_fn:  f.callee.map(|c| format!("ser:{}", rva(c))),
                           target:   ser_target(&r),
                           elem_size: ser_elem(&r),
                           sources:  BTreeSet::from([Source::Serialize]),
                        }
                     })
                     .collect(),
                  sources: BTreeSet::from([Source::Serialize]),
               }
            })
            .collect(),
         gaps:      Vec::new(),
         functions: e.funcs.iter().copied().map(rva).collect(),
         size: None,
      });
   }
   let sizes = strides
      .into_inner()
      .into_iter()
      .filter_map(|(func, size)| Some((rva(func), size?)))
      .collect::<HashMap<String, usize>>();
   for ty in &mut types {
      let mut seen = ty.functions.iter().filter_map(|f| sizes.get(f).copied()).collect::<Vec<_>>();
      seen.sort_unstable();
      seen.dedup();
      if let [size] = seen.as_slice() {
         ty.size = Some(*size);
      }
   }
   for ((name, entries), funcs) in de {
      add_deserialize(&mut types, name, entries, funcs.into_iter().map(rva).collect());
   }
   types.sort_by(|a, b| a.name.cmp(&b.name).then(b.fields.len().cmp(&a.fields.len())));
   types
}

/// Marks the fields or variants a deserialize table names on the same-named
/// type sharing the most of them, adding the ones it lacks without offsets,
/// or adds a type of its own. Variants are told from fields by their case.
fn add_deserialize(types: &mut Vec<Type>, name: String, entries: Vec<String>, funcs: Vec<String>) {
   let shared = |ty: &Type| {
      entries
         .iter()
         .filter(|e| {
            ty.fields.iter().any(|f| f.name == **e || f.wire.as_ref() == Some(e))
               || ty.variants.iter().any(|v| v.name == **e)
         })
         .count()
   };
   let best = types
      .iter()
      .enumerate()
      .filter(|(_, ty)| ty.name == name)
      .map(|(at, ty)| (at, shared(ty)))
      .max_by_key(|&(_, count)| count)
      .filter(|&(_, count)| count * 2 >= entries.len());
   let Some((at, _)) = best else {
      let variants = entries.iter().all(|e| crate::scan::is_type(e));
      let from = || BTreeSet::from([Source::Deserialize]);
      types.push(Type {
         name,
         kind: if variants { Kind::Enum } else { Kind::Struct },
         sources: from(),
         fields: if variants {
            Vec::new()
         } else {
            entries
               .iter()
               .map(|e| {
                  Field {
                     name:     e.clone(),
                     wire:     None,
                     offset:   None,
                     size:     None,
                     max_size: None,
                     ty:       None,
                     type_fn:  None,
                     target:   None,
                     elem_size: None,
                     sources:  from(),
                  }
               })
               .collect()
         },
         variants: if variants {
            entries
               .iter()
               .enumerate()
               .map(|(index, e)| {
                  Variant {
                     name:    e.clone(),
                     index:   Some(index as u64),
                     fields:  Vec::new(),
                     sources: from(),
                  }
               })
               .collect()
         } else {
            Vec::new()
         },
         gaps: Vec::new(),
         functions: funcs,
         size: None,
      });
      return;
   };
   let ty = &mut types[at];
   ty.sources.insert(Source::Deserialize);
   ty.functions.extend(funcs);
   for entry in entries {
      if let Some(field) =
         ty.fields.iter_mut().find(|f| f.name == entry || f.wire.as_ref() == Some(&entry))
      {
         field.sources.insert(Source::Deserialize);
      } else if let Some(variant) = ty.variants.iter_mut().find(|v| v.name == entry) {
         variant.sources.insert(Source::Deserialize);
      } else if ty.kind == Kind::Struct {
         ty.fields.push(Field {
            name:     entry,
            wire:     None,
            offset:   None,
            size:     None,
            max_size: None,
            ty:       None,
            type_fn:  None,
            target:   None,
            elem_size: None,
            sources:  BTreeSet::from([Source::Deserialize]),
         });
      }
   }
}

/// Names each anonymous serializer copy after the named serde shape, or else
/// the Debug struct, or else the `--names` reference struct, whose fields sit
/// at the same offsets under the same names for at least 3 in 4 of its placed
/// fields; drops the rest.
fn adopt(
   anon: Vec<SerStruct>,
   named: &mut Vec<SerStruct>,
   dbg: &[DbgType],
   reference: &[Reference],
   owner: &mut HashMap<usize, String>,
) {
   // Each (name, offset) to the shapes holding it.
   let mut serde_at = HashMap::<(String, usize), Vec<usize>>::new();
   for (at, s) in named.iter().enumerate() {
      for f in &s.fields {
         if let Some(off) = f.off {
            serde_at.entry((f.key.clone(), off)).or_default().push(at);
         }
      }
   }
   let mut debug_at = HashMap::<(String, usize), Vec<usize>>::new();
   for (at, d) in dbg.iter().enumerate() {
      if d.name.is_some() {
         for f in &d.variants[0].1 {
            if let Some(off) = f.off {
               debug_at.entry((f.name.clone(), off)).or_default().push(at);
            }
         }
      }
   }
   let mut reference_at = HashMap::<(String, usize), Vec<usize>>::new();
   for (at, (_, fields)) in reference.iter().enumerate() {
      for (key, off) in fields {
         reference_at.entry((key.clone(), *off)).or_default().push(at);
      }
   }
   let best = |a: &SerStruct, index: &HashMap<(String, usize), Vec<usize>>| {
      let mut counts = HashMap::<usize, usize>::new();
      for f in &a.fields {
         for &at in f.off.and_then(|off| index.get(&(f.key.clone(), off))).into_iter().flatten() {
            *counts.entry(at).or_default() += 1;
         }
      }
      let placed = a.fields.iter().filter(|f| f.off.is_some()).count();
      counts
         .into_iter()
         .filter(|&(_, count)| count >= 2 && count * 4 >= placed * 3)
         .max_by_key(|&(at, count)| (count, std::cmp::Reverse(at)))
         .map(|(at, _)| at)
   };
   let mut adopted = Vec::new();
   for a in anon {
      if let Some(at) = best(&a, &serde_at) {
         let s = &mut named[at];
         for f in a.fields {
            if !s.fields.iter().any(|known| known.key == f.key) {
               s.fields.push(f);
            }
         }
         for &func in &a.funcs {
            owner.entry(func).or_insert_with(|| s.name.clone());
         }
         s.funcs.extend(a.funcs);
      } else if let Some(at) = best(&a, &debug_at)
         && let Some(name) = &dbg[at].name
      {
         for &func in &a.funcs {
            owner.entry(func).or_insert_with(|| name.clone());
         }
         adopted.push(SerStruct {
            name: name.clone(),
            ..a
         });
      } else if let Some(name) = from_reference(&a, &reference_at, reference) {
         for &func in &a.funcs {
            owner.entry(func).or_insert_with(|| name.clone());
         }
         adopted.push(SerStruct {
            name: name.clone(),
            borrowed: true,
            ..a
         });
      }
   }
   named.extend(adopted);
}

/// The reference struct name holding most of `a`'s placed fields at the same
/// offsets, at least 2 and 3 in 4, when no other name ties it. Unrelated
/// small structs share keys at equal offsets (`ForumTag` and
/// `CreateChannelTag`), and the tie rule keeps them unnamed: on Android 356207
/// against Windows it named 107 of the natively named types right and 2 wrong.
fn from_reference<'r>(
   a: &SerStruct,
   index: &HashMap<(String, usize), Vec<usize>>,
   reference: &'r [Reference],
) -> Option<&'r String> {
   let mut counts = HashMap::<usize, usize>::new();
   for f in &a.fields {
      for &at in f.off.and_then(|off| index.get(&(f.key.clone(), off))).into_iter().flatten() {
         *counts.entry(at).or_default() += 1;
      }
   }
   let placed = a.fields.iter().filter(|f| f.off.is_some()).count();
   let top = counts.values().copied().filter(|&count| count >= 2 && count * 4 >= placed * 3).max()?;
   let mut names = counts.iter().filter(|&(_, &count)| count == top).map(|(&at, _)| &reference[at].0);
   let name = names.next()?;
   names.all(|other| other == name).then_some(name)
}

struct Names<'a> {
   base:      usize,
   leaves:    &'a Leaves<'a>,
   fmt_size:  &'a HashMap<usize, usize>,
   dbg:       &'a [DbgType],
   fmt_owner: &'a HashMap<usize, usize>,
   dbg_name:  &'a dyn Fn(&DbgType) -> String,
}

impl Names<'_> {
   fn field(&self, f: &DbgField, depth: usize) -> Field {
      let size = f.size.or_else(|| (!f.by_ref).then(|| self.fmt_size.get(&f.fmt).copied()).flatten());
      Field {
         name:     f.name.clone(),
         wire:     None,
         offset:   f.off,
         size,
         max_size: None,
         // `fmt` describes `&T` here.
         ty:       self.ty(f.fmt, size, depth, f.by_ref).map(|ty| {
            if f.by_ref { ty.strip_prefix('&').map_or_else(|| ty.clone(), str::to_owned) } else { ty }
         }),
         type_fn:  Some(format!("fmt:{:#x}", f.fmt - self.base)),
         target:   self.target(f.fmt, 0),
         elem_size: None,
         sources:  BTreeSet::from([Source::Debug]),
      }
   }

   /// The recovered struct whose Debug `fmt` is `fmt`, through `Option`, or
   /// the element type of a `Vec` of one.
   fn target(&self, fmt: usize, depth: usize) -> Option<Target> {
      let fmt = self.leaves.canon(fmt);
      if let Some(&owner) = self.fmt_owner.get(&fmt) {
         let d = &self.dbg[owner];
         if let Some(name) = &d.name {
            return Some(Target {
               name:     name.clone(),
               function: format!("{:#x}", d.funcs[0] - self.base),
               seq:      false,
            });
         }
         let (_, fields) = d.variants.iter().find(|(v, _)| v == "Some")?;
         return match fields.as_slice() {
            [only] if depth < 2 && (self.dbg_name)(d) == "Option" => self.target(only.fmt, depth + 1),
            _ => None,
         };
      }
      match self.leaves.leaf(fmt)? {
         (
            Leaf::List(Some(item)),
            Access::Slice {
               ptr: 8,
               add: 0,
               derefs: 0,
            },
         ) if depth < 2 => {
            let inner = self.target(item, depth + 1)?;
            (!inner.seq).then_some(Target { seq: true, ..inner })
         },
         _ => None,
      }
   }

   /// The name of the type whose Debug `fmt` is `fmt`: a recovered type,
   /// generic enums with their payload's type, or a primitive or collection.
   fn ty(&self, fmt: usize, size: Option<usize>, depth: usize, by_ref: bool) -> Option<String> {
      let fmt = self.leaves.canon(fmt);
      let size = size.or_else(|| (!by_ref).then(|| self.fmt_size.get(&fmt).copied()).flatten());
      let nested = |fmt: usize| {
         if depth >= 3 {
            return "_".to_owned();
         }
         self.ty(fmt, None, depth + 1, false).unwrap_or_else(|| "?".to_owned())
      };
      let Some(&owner) = self.fmt_owner.get(&fmt) else {
         let (found, access) = self.leaves.leaf(fmt)?;
         return Some(leaf::name(found, access, size, &nested));
      };
      let d = &self.dbg[owner];
      let name = (self.dbg_name)(d);
      let inner = |variant: &str| {
         let (_, fields) = d.variants.iter().find(|(v, _)| v == variant)?;
         let [only] = fields.as_slice() else {
            return None;
         };
         Some(nested(only.fmt))
      };
      Some(match name.as_str() {
         "Option" => format!("Option<{}>", inner("Some").unwrap_or_else(|| "?".to_owned())),
         "Result" => {
            format!(
               "Result<{}, {}>",
               inner("Ok").unwrap_or_else(|| "?".to_owned()),
               inner("Err").unwrap_or_else(|| "?".to_owned())
            )
         },
         _ => name,
      })
   }
}

fn read_serde(
   fact: &Facts,
   structs: &mut Vec<SerStruct>,
   anon: &mut Vec<SerStruct>,
   enums: &mut BTreeMap<String, SerEnum>,
   owner: &mut HashMap<usize, String>,
) {
   // A struct, or an enum variant's fields, being filled.
   enum Open {
      None,
      Struct(usize),
      Variant,
   }
   // Fields before any name call: a copy whose `serialize_struct` was
   // inlined away, named later if its shape matches a named one.
   let mut open = Open::Struct(0);
   let mut groups: Vec<(Option<String>, Vec<(String, Option<Ptr>, Option<usize>)>)> =
      vec![(None, Vec::new())];
   let mut variant_fields: Vec<((String, u64), Vec<(String, Option<Ptr>, Option<usize>)>)> =
      Vec::new();
   let mut variants = Vec::<(String, u64, String, Option<Ptr>)>::new();
   let mut last_unpaired = false;
   let mut key = None::<&String>;
   for event in &fact.events {
      if let (Event::SerValue { ptr, callee }, Some(name)) = (event, key.take()) {
         let entry = (name.clone(), Some(*ptr), *callee);
         match &open {
            Open::Struct(at) => groups[*at].1.push(entry),
            Open::Variant => {
               if let Some(last) = variant_fields.last_mut() {
                  last.1.push(entry);
               }
            },
            Open::None => {},
         }
         last_unpaired = false;
         continue;
      }
      match event {
         Event::Str { name } if !matches!(open, Open::None) => {
            key = Some(name);
            last_unpaired = false;
         },
         Event::SerName { name } => {
            groups.push((Some(name.clone()), Vec::new()));
            open = Open::Struct(groups.len() - 1);
            last_unpaired = false;
         },
         Event::SerVariant {
            ty,
            index,
            variant,
            payload,
            ..
         } => {
            let newtype = match payload {
               Payload::Newtype(ptr) => Some(*ptr),
               _ => None,
            };
            variants.push((ty.clone(), *index, variant.clone(), newtype));
            open = match payload {
               Payload::Fields => {
                  variant_fields.push(((ty.clone(), *index), Vec::new()));
                  Open::Variant
               },
               _ => Open::None,
            };
            last_unpaired = false;
         },
         Event::SerField { key, ptr, callee } => {
            let entry = (key.clone(), *ptr, *callee);
            match &open {
               Open::Struct(at) => groups[*at].1.push(entry),
               Open::Variant => {
                  if let Some(last) = variant_fields.last_mut() {
                     last.1.push(entry);
                  }
               },
               Open::None => continue,
            }
            last_unpaired = ptr.is_none();
         },
         Event::SerValue { ptr, callee } if last_unpaired => {
            let last = match &open {
               Open::Struct(at) => groups[*at].1.last_mut(),
               Open::Variant => variant_fields.last_mut().and_then(|v| v.1.last_mut()),
               Open::None => None,
            };
            if let Some(last) = last {
               last.1 = Some(*ptr);
               last.2 = *callee;
            }
            last_unpaired = false;
         },
         _ => last_unpaired = false,
      }
   }
   for (name, fields) in groups {
      if fields.is_empty() {
         continue;
      }
      let this = this(fields.iter().filter_map(|f| f.1));
      let into = if let Some(name) = &name {
         owner.entry(fact.func).or_insert_with(|| name.clone());
         &mut *structs
      } else {
         &mut *anon
      };
      into.push(SerStruct {
         name: name.unwrap_or_default(),
         borrowed: false,
         fields: fields
            .into_iter()
            .map(|(key, ptr, callee)| {
               SerField {
                  key,
                  off: offset(ptr, this),
                  callee,
               }
            })
            .collect(),
         funcs: vec![fact.func],
      });
   }
   let this = this(
      variants
         .iter()
         .filter_map(|v| v.3)
         .chain(variant_fields.iter().flat_map(|v| v.1.iter().filter_map(|f| f.1))),
   );
   for (ty, index, variant, newtype) in variants {
      owner.entry(fact.func).or_insert_with(|| ty.clone());
      let e = enums.entry(ty.clone()).or_default();
      if !e.funcs.contains(&fact.func) {
         e.funcs.push(fact.func);
      }
      let mut fields = variant_fields
         .iter()
         .find(|(key, _)| key.0 == ty && key.1 == index)
         .map_or_default(|(_, fields)| {
            fields
               .iter()
               .map(|(key, ptr, callee)| {
                  SerField {
                     key:    key.clone(),
                     off:    offset(*ptr, this),
                     callee: *callee,
                  }
               })
               .collect::<Vec<_>>()
         });
      if let Some(ptr) = newtype {
         fields.push(SerField {
            key:    "0".to_owned(),
            off:    offset(Some(ptr), this),
            callee: None,
         });
      }
      let slot = e.variants.entry(index).or_insert_with(|| (variant.clone(), Vec::new()));
      if slot.1.is_empty() {
         slot.1 = fields;
      }
   }
}

fn read_debug(leaves: &Leaves<'_>, fact: &Facts) -> Option<DbgType> {
   let mut calls = Vec::<(&String, bool, &Vec<DebugField>)>::new();
   let mut formatters = Vec::new();
   // Lone names, with the receiver they were passed.
   let mut lone = Vec::<(&String, Val)>::new();
   for (event, &recv) in fact.events.iter().zip(&fact.recv) {
      match event {
         Event::Debug {
            name,
            tuple,
            fields,
         } => {
            calls.push((name, *tuple, fields));
            formatters.push(recv);
         },
         Event::Str { name } | Event::SerName { name } | Event::SerField { key: name, .. } => {
            lone.push((name, recv));
         },
         _ => {},
      }
   }
   if calls.is_empty() {
      return None;
   }
   let this = this(calls.iter().flat_map(|c| c.2.iter().filter_map(|f| f.ptr)));
   // `write_str(f, "None")` beside `debug_tuple(f, "Some", ..)`: the same
   // formatter, or its `buf` loaded out of it when `write_str` is inlined,
   // which no serializer state ever is.
   let ours = |recv: Val| {
      recv != Val::Unknown
         && formatters.iter().any(|&f| {
            f == recv
               || matches!((f, recv), (Val::Arg { arg, .. }, Val::Loaded { arg: from, .. }) if arg == from)
         })
   };
   let units = lone
      .into_iter()
      .filter(|&(name, recv)| crate::scan::is_type(name) && ours(recv))
      .map(|(name, _)| name)
      .collect::<Vec<_>>();
   let field = |(at, f): (usize, &DebugField)| {
      DbgField {
         name: f.name.clone().unwrap_or_else(|| at.to_string()),
         off:  offset(f.ptr, this),
         size: (!f.ptr.is_some_and(|p| p.indirect)).then_some(f.vtable.size),
         fmt:  leaves.canon(f.vtable.fmt),
         by_ref: f.ptr.is_some_and(|p| p.indirect) && leaves.canon(f.vtable.fmt) == f.vtable.fmt,
      }
   };
   let distinct = calls.iter().map(|c| c.0).collect::<BTreeSet<_>>();
   if distinct.len() == 1 && units.is_empty() {
      let (name, _, fields) = calls[0];
      return Some(DbgType {
         name:     Some(name.clone()),
         variants: vec![(name.clone(), fields.iter().enumerate().map(field).collect())],
         funcs:    vec![fact.func],
      });
   }
   let mut variants = Vec::<(String, Vec<DbgField>)>::new();
   for (name, _, fields) in calls {
      if !variants.iter().any(|(v, _)| v == name) {
         variants.push((name.clone(), fields.iter().enumerate().map(field).collect()));
      }
   }
   for name in units {
      if !variants.iter().any(|(v, _)| v == name) {
         variants.push((name.clone(), Vec::new()));
      }
   }
   Some(DbgType {
      name: None,
      variants,
      funcs: vec![fact.func],
   })
}

/// A recovered type's serializer that a field serializer reaches.
#[derive(Clone)]
struct Reached {
   /// The type and its serializer, `None` for a sequence of elements no
   /// recovered serializer writes.
   name:   Option<String>,
   func:   Option<usize>,
   /// A loop sits on the way: the field is a sequence of the type.
   seq:    bool,
   /// The loop's one pointer step, when the loop calls the type's serializer
   /// itself: the element size.
   stride: Option<usize>,
   /// The function holding that loop, and where the loop starts.
   walk:   Option<(usize, usize)>,
}

/// The first recovered serializer within four calls of `callee`, breadth
/// first through functions under 2 KiB, 256 functions at most.
fn serde_type(ix: &Index<'_>, callee: usize, owner: &HashMap<usize, String>) -> Option<Reached> {
   const DEPTH: usize = 4;
   const MOST: usize = 256;
   // Each function with its parent node and the call site in the parent.
   let mut nodes = vec![(callee, usize::MAX, 0_usize)];
   let mut seen = HashSet::from([callee]);
   let mut start = 0;
   for depth in 0..=DEPTH {
      let end = nodes.len();
      if let Some(at) = (start..end).find(|&at| owner.contains_key(&nodes[at].0)) {
         let func = nodes[at].0;
         let mut reached = Reached {
            name: Some(owner[&func].clone()),
            func: Some(func),
            seq: false,
            stride: None,
            walk: None,
         };
         // The innermost loop on the path back to `callee`.
         let mut child = at;
         while let Some(&(_, parent, site)) = nodes.get(child).filter(|node| node.1 != usize::MAX) {
            // A loop stepping a pointer by a constant walks elements; others
            // (retries, map probing) say nothing.
            if let Some((head, stride)) = loop_around(ix, nodes[parent].0, site) {
               reached.seq = true;
               reached.stride = (child == at).then_some(stride);
               reached.walk = Some((nodes[parent].0, head));
               break;
            }
            child = parent;
         }
         return Some(reached);
      }
      if depth == DEPTH {
         break;
      }
      for at in start..end {
         let f = nodes[at].0;
         let Some(func) = ix.function(f).filter(|func| func.start == f && func.size() < 0x800) else {
            continue;
         };
         for (site, next) in callees(ix, &func).into_iter().take(24) {
            if nodes.len() < MOST && seen.insert(next) {
               nodes.push((next, at, site));
            }
         }
      }
      start = end;
   }
   None
}

/// `func`'s calls with their sites, in order, plus code pointers it loads from
/// a slot, as ELF builds load a GOT entry into a register before a loop that
/// calls through it: those count as called at the next call through a register.
fn callees(ix: &Index<'_>, func: &phoenix_sigs::index::Func<'_>) -> Vec<(usize, usize)> {
   let mut found = func.calls_at();
   let steps = func.steps();
   for (at, step) in steps.iter().enumerate() {
      let Op::Global { target, store: false } = step.op else {
         continue;
      };
      let Some(code) = ix.image.read_usize(target).filter(|&code| ix.image.is_code(code)) else {
         continue;
      };
      let site = steps[at + 1..]
         .iter()
         .find(|later| {
            matches!(later.op, Op::Other)
               && matches!(later.native, phoenix_sigs::index::Native::X86(iced_x86::Mnemonic::Call))
         })
         .map_or(step.at, |later| later.at);
      found.push((site, code));
   }
   found.sort_unstable();
   found
}

/// Where a loop of `func` around `site` starts, and the one constant it adds
/// to a register: the element size when it walks a slice.
fn loop_around(ix: &Index<'_>, func: usize, site: usize) -> Option<(usize, usize)> {
   let func = ix.function(func)?;
   let steps = func.steps();
   let (head, tail) = steps.iter().find_map(|step| {
      match step.op {
         Op::Branch(to) | Op::Jump(to) if func.start <= to && to <= site && site < step.at => {
            Some((to, step.at))
         },
         _ => None,
      }
   })?;
   let sp = ix.isa.sp();
   let mut strides = steps
      .iter()
      .filter(|step| (head..=tail).contains(&step.at))
      .filter_map(|step| {
         match step.op {
            Op::Offset { reg, base, offset }
               if reg == base && reg != sp && (2..0x1_0000).contains(&offset) =>
            {
               Some(offset as usize)
            },
            _ => None,
         }
      })
      .collect::<Vec<usize>>();
   strides.sort_unstable();
   strides.dedup();
   match strides.as_slice() {
      [one] => Some((head, *one)),
      _ => None,
   }
}

/// The functions serializers call right before looping over a sequence of a
/// recovered type (`serialize_seq`): those called ahead of the loop by at
/// least three such loops.
fn seq_openers<'a>(ix: &Index<'_>, reached: impl Iterator<Item = &'a Reached>) -> HashSet<usize> {
   let walks = reached.filter_map(|r| r.walk).collect::<HashSet<(usize, usize)>>();
   let mut counts = HashMap::<usize, usize>::new();
   for (func, head) in walks {
      let Some(func) = ix.function(func).filter(|f| f.start == func) else {
         continue;
      };
      let mut before = callees(ix, &func)
         .into_iter()
         .filter(|&(site, _)| site < head)
         .map(|(_, callee)| callee)
         .collect::<Vec<usize>>();
      before.sort_unstable();
      before.dedup();
      for callee in before {
         *counts.entry(callee).or_default() += 1;
      }
   }
   counts.into_iter().filter(|&(_, count)| count >= 3).map(|(callee, _)| callee).collect()
}

/// For a field serializer reaching no recovered type: a loop within three
/// calls that opens with a `serialize_seq` and steps a pointer by whole words
/// still shows a sequence, and its element size.
fn unnamed_seq(ix: &Index<'_>, callee: usize, openers: &HashSet<usize>) -> Option<usize> {
   const MOST: usize = 32;
   let mut nodes = vec![callee];
   let mut seen = HashSet::from([callee]);
   let mut at = 0;
   while at < nodes.len() && nodes.len() < MOST {
      let f = nodes[at];
      at += 1;
      let Some(func) = ix.function(f).filter(|func| func.start == f && func.size() < 0x800) else {
         continue;
      };
      let calls = callees(ix, &func);
      for &(site, next) in &calls {
         if let Some((head, stride)) = loop_around(ix, f, site)
            && stride >= 8
            && stride.is_multiple_of(8)
            && calls.iter().any(|&(before, opener)| before < head && openers.contains(&opener))
         {
            return Some(stride);
         }
         if seen.insert(next) {
            nodes.push(next);
         }
      }
   }
   None
}

fn dedupe<T: Clone + HasFuncs>(items: Vec<T>, key: impl Fn(&T) -> String) -> Vec<T> {
   let mut seen = HashMap::<String, usize>::new();
   let mut out = Vec::<T>::new();
   for item in items {
      let k = key(&item);
      if let Some(&at) = seen.get(&k) {
         out[at].funcs_mut().extend(item.funcs_ref());
      } else {
         seen.insert(k, out.len());
         out.push(item);
      }
   }
   out
}

trait HasFuncs {
   fn funcs_mut(&mut self) -> &mut Vec<usize>;
   fn funcs_ref(&self) -> Vec<usize>;
}

impl HasFuncs for SerStruct {
   fn funcs_mut(&mut self) -> &mut Vec<usize> {
      &mut self.funcs
   }

   fn funcs_ref(&self) -> Vec<usize> {
      self.funcs.clone()
   }
}

impl HasFuncs for DbgType {
   fn funcs_mut(&mut self) -> &mut Vec<usize> {
      &mut self.funcs
   }

   fn funcs_ref(&self) -> Vec<usize> {
      self.funcs.clone()
   }
}

/// Bounds each sizeless field by the next known offset, and lists the bytes
/// past a sized field that the next one does not start at.
fn finish(mut ty: Type) -> Type {
   let mut known = ty
      .fields
      .iter()
      .enumerate()
      .filter_map(|(at, f)| Some((f.offset?, at)))
      .collect::<Vec<_>>();
   known.sort_unstable();
   for pair in known.windows(2) {
      let ((off, at), (next, _)) = (pair[0], pair[1]);
      if next == off {
         continue;
      }
      let field = &mut ty.fields[at];
      match field.size {
         Some(size) if off + size < next => {
            ty.gaps.push(Gap {
               start: off + size,
               end:   next,
            });
         },
         Some(_) => {},
         None => field.max_size = Some(next - off),
      }
   }
   if let Some(&(first, _)) = known.first()
      && first > 0
   {
      ty.gaps.insert(0, Gap {
         start: 0,
         end:   first,
      });
   }
   ty
}
