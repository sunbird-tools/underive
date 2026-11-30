//! Types assembled from every function's [`Event`]s: copies deduplicated by
//! name and shape, serde's and Debug's views merged, field types resolved.

use std::collections::{
   BTreeMap,
   BTreeSet,
   HashMap,
};

use phoenix_sigs::index::Index;
use serde::Serialize;

use crate::{
   flow::Val,
   leaf::{
      self,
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
   (Some(ptr.base) == this && (0..MAX_OFFSET).contains(&ptr.off)).then(|| ptr.off as usize)
}

/// The base most of `ptrs` point into, `self`.
fn this(ptrs: impl Iterator<Item = Ptr>) -> Option<Base> {
   let mut counts = BTreeMap::<Base, usize>::new();
   for ptr in ptrs {
      *counts.entry(ptr.base).or_default() += 1;
   }
   counts.into_iter().max_by_key(|&(_, count)| count).map(|(base, _)| base)
}

pub fn build(ix: &Index<'_>, facts: &[Facts]) -> Vec<Type> {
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
   adopt(anon, &mut ser_structs, &dbg, &mut ser_owner);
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

   let ser_type = |callee: Option<usize>| serde_type(ix, callee?, &ser_owner);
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
               if field.ty.is_none() {
                  field.ty = ser_type(wire.callee);
               }
            }
            fields.push(field);
         }
      }
      for f in &s.fields {
         if fields.iter().any(|field| field.offset.is_some() && field.offset == f.off) {
            continue;
         }
         fields.push(Field {
            name:     f.key.clone(),
            wire:     None,
            offset:   f.off,
            size:     None,
            max_size: None,
            ty:       ser_type(f.callee),
            type_fn:  f.callee.map(|c| format!("ser:{}", rva(c))),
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
                        Field {
                           name:     f.key.clone(),
                           wire:     None,
                           offset:   f.off,
                           size:     None,
                           max_size: None,
                           ty:       ser_type(f.callee),
                           type_fn:  f.callee.map(|c| format!("ser:{}", rva(c))),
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
      });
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
            sources:  BTreeSet::from([Source::Deserialize]),
         });
      }
   }
}

/// Names each anonymous serializer copy after the named serde shape, or else
/// the Debug struct, whose fields sit at the same offsets under the same names
/// for at least 3 in 4 of its placed fields; drops the rest.
fn adopt(
   anon: Vec<SerStruct>,
   named: &mut Vec<SerStruct>,
   dbg: &[DbgType],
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
      }
   }
   named.extend(adopted);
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
            if f.by_ref { ty.strip_prefix('&').map_or(ty.clone(), str::to_owned) } else { ty }
         }),
         type_fn:  Some(format!("fmt:{:#x}", f.fmt - self.base)),
         sources:  BTreeSet::from([Source::Debug]),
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
      Variant(String, u64),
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
            Open::Variant(..) => {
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
               Payload::Newtype(ptr) => *ptr,
               _ => None,
            };
            variants.push((ty.clone(), *index, variant.clone(), newtype));
            open = match payload {
               Payload::Fields(_) => {
                  variant_fields.push(((ty.clone(), *index), Vec::new()));
                  Open::Variant(ty.clone(), *index)
               },
               _ => Open::None,
            };
            last_unpaired = false;
         },
         Event::SerField { key, ptr, callee } => {
            let entry = (key.clone(), *ptr, *callee);
            match &open {
               Open::Struct(at) => groups[*at].1.push(entry),
               Open::Variant(..) => {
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
               Open::Variant(..) => variant_fields.last_mut().and_then(|v| v.1.last_mut()),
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
         .map(|(_, fields)| {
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
         })
         .unwrap_or_default();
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

/// The serde type a field serializer reaches within two calls.
fn serde_type(ix: &Index<'_>, callee: usize, owner: &HashMap<usize, String>) -> Option<String> {
   let mut level = vec![callee];
   for _ in 0..3 {
      if let Some(name) = level.iter().find_map(|f| owner.get(f)) {
         return Some(name.clone());
      }
      level = level
         .iter()
         .filter_map(|&f| ix.function(f).filter(|func| func.start == f && func.size() < 0x800))
         .flat_map(|func| func.calls().into_iter().take(16))
         .collect();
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
