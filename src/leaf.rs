//! Types a Debug `fmt` gives away without a `debug_struct` call: primitives,
//! strings and collections, told apart by the code core and alloc ship for
//! them.
//!
//! - `bool` loads `"true"` and `"false"`.
//! - Integers test the `{:x?}` flags and branch to `LowerHex`, `UpperHex` or
//!   Display: a flags load, two branches, a jump.
//! - Floats branch on the flags into SSE compares.
//! - `str` writes `'"'` first and compares against `'"'` and `'\\'`.
//! - `String`, `&str`, `Arc<str>`, `Vec<T>` and `&[T]` load a pointer and a
//!   length and jump to the `str` or slice `fmt`, where the word offsets tell
//!   the owner apart.
//! - A slice, set or map `fmt` passes each element's vtable to the builder's
//!   `entry`.

use std::{
   cell::RefCell,
   collections::HashMap,
};

use iced_x86::Mnemonic;
use phoenix_sigs::index::{
   Index,
   Native,
   Op,
};

use crate::{
   flow::{
      self,
      Val,
   },
   scan::vtable,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leaf {
   Bool,
   Int,
   Float,
   Str,
   /// Elements' `fmt` (key and value for a map) when an `entry` call shows it.
   List(Option<usize>),
   Map(Option<(usize, usize)>),
}

/// How a forwarder reaches the data it hands on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
   Direct,
   /// `(ptr, len)` loaded from these offsets of `self`, after `derefs` loads.
   Slice { ptr: isize, add: isize, derefs: u8 },
}

pub struct Leaves<'a> {
   ix:    &'a Index<'a>,
   cache: RefCell<HashMap<usize, Option<(Leaf, Access)>>>,
}

impl<'a> Leaves<'a> {
   pub fn new(ix: &'a Index<'a>) -> Self {
      Self {
         ix,
         cache: RefCell::new(HashMap::new()),
      }
   }

   /// `fmt` past jump thunks and `<&T as Debug>::fmt` forwarders.
   pub fn canon(&self, mut fmt: usize) -> usize {
      let Some(this) = self.ix.isa.arg(0) else {
         return fmt;
      };
      for _ in 0..4 {
         let head = phoenix_sigs::index::op::decode_head(self.ix.image, self.ix.isa, fmt, fmt + 32, 2);
         fmt = match head.as_slice() {
            [first, ..] if matches!(first.op, Op::Jump(_)) => {
               let Op::Jump(target) = first.op else { unreachable!() };
               target
            },
            [load, jump]
               if matches!(load.op, Op::Load { reg, base, offset: 0, size: 8 } if reg == this && base == this) =>
            {
               match jump.op {
                  Op::Jump(target) => target,
                  _ => return fmt,
               }
            },
            _ => return fmt,
         };
      }
      fmt
   }

   pub fn leaf(&self, fmt: usize) -> Option<(Leaf, Access)> {
      if let Some(&known) = self.cache.borrow().get(&fmt) {
         return known;
      }
      // A forwarder cycle reads as nothing rather than recursing.
      self.cache.borrow_mut().insert(fmt, None);
      let found = self.classify(fmt);
      self.cache.borrow_mut().insert(fmt, found);
      found
   }

   fn classify(&self, fmt: usize) -> Option<(Leaf, Access)> {
      let (ix, isa) = (self.ix, self.ix.isa);
      let (this, f) = (isa.arg(0)?, isa.arg(1)?);
      let steps = phoenix_sigs::index::op::decode_head(ix.image, isa, fmt, fmt + 0x400, 80);
      let head = &steps[..steps.len().min(12)];
      let text = |want: &[u8]| {
         head.iter().any(|s| {
            matches!(s.op, Op::Addr { target, .. } if ix.image.read(target, want.len()) == Some(want))
         })
      };
      if text(b"true") && text(b"false") {
         return Some((Leaf::Bool, Access::Direct));
      }
      // A 4-byte flags load off the formatter.
      let flags = head
         .iter()
         .position(|s| matches!(s.op, Op::Load { base, size: 4, .. } if base == f));
      if let Some(at) = flags {
         let rest = &head[at + 1..];
         let float = rest.iter().any(|s| {
            matches!(
               s.native,
               Native::X86(
                  Mnemonic::Ucomisd | Mnemonic::Ucomiss | Mnemonic::Andpd | Mnemonic::Andps | Mnemonic::Cvtss2sd
               )
            )
         });
         if float {
            return Some((Leaf::Float, Access::Direct));
         }
         let ops = rest.iter().filter(|s| !matches!(s.op, Op::Other)).map(|s| s.op).collect::<Vec<_>>();
         if let [Op::Branch(_), Op::Branch(_), Op::Jump(_), ..] = ops.as_slice() {
            return Some((Leaf::Int, Access::Direct));
         }
      }
      let quote = steps[..steps.len().min(24)]
         .iter()
         .any(|s| matches!(s.op, Op::Imm { value: 0x22, .. }));
      let backslash = steps.iter().any(|s| matches!(s.op, Op::Cmp { value: 0x5C, .. }));
      if quote && backslash {
         return Some((Leaf::Str, Access::Direct));
      }
      if let Some(found) = self.forwarder(fmt, this) {
         return Some(found);
      }
      self.entries(fmt).map(|leaf| (leaf, Access::Direct))
   }

   /// Loads and moves ending in a jump to a `str` or collection `fmt`.
   fn forwarder(&self, fmt: usize, this: u8) -> Option<(Leaf, Access)> {
      let head = phoenix_sigs::index::op::decode_head(self.ix.image, self.ix.isa, fmt, fmt + 48, 8);
      let mut derefs = 0;
      let mut ptr = None;
      let mut add = 0;
      let mut target = None;
      // The register holding `self`, or what it pointed at.
      let mut base = this;
      for step in &head {
         match step.op {
            Op::Load {
               reg,
               base: from,
               offset,
               size: 8,
            } if from == base => {
               if ptr.is_none() && offset == 0 && reg != this {
                  // `[self]` is the pointer itself or a box around the data:
                  // which, the next load says.
                  derefs += 1;
                  base = reg;
                  ptr = Some(0);
               } else if ptr == Some(0) && derefs > 0 && offset > 0 {
                  // A field of what `[self]` points at: `self` is a reference
                  // or box around the owner, and this is its pointer.
                  ptr = Some(offset);
               } else if ptr.is_none() {
                  ptr = Some(offset);
               }
            },
            Op::Load { .. } | Op::Move { .. } => {},
            Op::Offset { offset, .. } => add = offset,
            Op::Jump(to) => {
               target = Some(to);
               break;
            },
            _ => return None,
         }
      }
      let target = self.canon(target?);
      let (leaf, _) = self.leaf(target)?;
      if !matches!(leaf, Leaf::Str | Leaf::List(_) | Leaf::Map(_)) {
         return None;
      }
      let ptr = ptr?;
      // `[self]` then `[that + 8]`: a box or reference around the owner.
      let derefs = u8::from(derefs > 0 && ptr > 0);
      Some((leaf, Access::Slice { ptr, add, derefs }))
   }

   /// A collection `fmt`: a call taking an element's vtable third (`entry`),
   /// or a key's third and a value's fifth, in it or one call down.
   fn entries(&self, fmt: usize) -> Option<Leaf> {
      let ix = self.ix;
      let func = ix.function(fmt).filter(|func| func.start == fmt && func.size() < 0x400)?;
      let look = |func: &phoenix_sigs::index::Func<'_>| {
         let mut seen = None;
         flow::walk(ix, func, |call, _| {
            if seen.is_some() {
               return;
            }
            let table = |val: Val| vtable(ix, val).map(|v| self.canon(v.fmt));
            seen = match (table(call.args[2]), table(call.args[4])) {
               (Some(key), Some(value)) => Some(Leaf::Map(Some((key, value)))),
               (Some(item), None) => Some(Leaf::List(Some(item))),
               _ => None,
            };
         });
         seen
      };
      look(&func).or_else(|| {
         func
            .calls()
            .into_iter()
            .take(4)
            .filter_map(|callee| ix.function(callee).filter(|f| f.start == callee && f.size() < 0x400))
            .find_map(|inner| look(&inner))
      })
   }
}

/// A name for a leaf of `size` bytes reached through `access`.
pub fn name(leaf: Leaf, access: Access, size: Option<usize>, elem: &dyn Fn(usize) -> String) -> String {
   let int = |size: Option<usize>| {
      match size {
         Some(1) => "u8/i8".to_owned(),
         Some(2) => "u16/i16".to_owned(),
         Some(4) => "u32/i32".to_owned(),
         Some(8) => "u64/i64".to_owned(),
         Some(16) => "u128/i128".to_owned(),
         _ => "int".to_owned(),
      }
   };
   let inner = match leaf {
      Leaf::Bool => return "bool".to_owned(),
      Leaf::Int => return int(size),
      Leaf::Float => {
         return match size {
            Some(4) => "f32",
            Some(8) => "f64",
            _ => "float",
         }
         .to_owned();
      },
      Leaf::Str => "str".to_owned(),
      Leaf::List(item) => format!("[{}]", item.map_or_else(|| "?".to_owned(), elem)),
      Leaf::Map(kv) => {
         let (k, v) = kv.map_or_else(|| ("?".to_owned(), "?".to_owned()), |(k, v)| (elem(k), elem(v)));
         return format!("Map<{k}, {v}>");
      },
   };
   let owned = |inner: &str| {
      if inner == "str" { "String".to_owned() } else { format!("Vec<{}>", &inner[1..inner.len() - 1]) }
   };
   match access {
      Access::Direct => inner,
      Access::Slice { ptr: 8, add: 0, derefs: 0 } => owned(&inner),
      Access::Slice { ptr: 8, add: 0, derefs: 1 } => format!("&{}", owned(&inner)),
      Access::Slice { add: 16, .. } => format!("Arc<{inner}>"),
      Access::Slice { ptr: 0, derefs: 0, .. } => format!("&{inner}"),
      Access::Slice { .. } => format!("{inner}-like"),
   }
}
