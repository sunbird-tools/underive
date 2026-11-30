//! What each function's calls say about the types it serializes or formats,
//! read from argument shapes alone, so no callee needs a symbol:
//!
//! - `serialize_struct(ser, "Name", len, n)`: a type name, then
//!   `serialize_field(state, "key", len, &self.field)` once per field.
//! - `serialize_{unit,newtype,struct,tuple}_variant(ser, "Enum", len, index,
//!   "Variant", len, ..)`.
//! - `debug_struct_field{N}_finish(f, "Name", len, ("a", len, &self.a,
//!   &<A as Debug> vtable) * N)`, `debug_struct_fields_finish(f, "Name", len,
//!   &NAMES, n, &values, n)` and the `debug_tuple_*` forms.
//! - `write_str(f, "Variant", len)` beside those, for unit variants.

use phoenix_sigs::index::{
   Func,
   Index,
};

use crate::flow::{
   self,
   Call,
   MAX_ARGS,
   Val,
};

/// A pointer into the value a function works on: `base` plus `off`, passed
/// directly or through a stack slot holding it (`&&self.last`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ptr {
   pub base:     Base,
   pub off:      isize,
   pub indirect: bool,
}

/// Where a function's `self` comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Base {
   /// An argument.
   Arg(u8),
   /// A word loaded through an argument.
   Loaded(u8, flow::Path),
}

/// A Debug vtable's `size` and `fmt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vtable {
   pub addr: usize,
   pub size: usize,
   pub fmt:  usize,
}

#[derive(Clone, Debug)]
pub struct DebugField {
   /// `None` for a tuple field.
   pub name:   Option<String>,
   pub ptr:    Option<Ptr>,
   pub vtable: Vtable,
}

#[derive(Clone, Debug)]
pub enum Event {
   /// `serialize_struct` or its relatives, opening a struct.
   SerName { name: String },
   /// A field key, with the field it serializes when the same call takes it.
   SerField {
      key:    String,
      ptr:    Option<Ptr>,
      callee: Option<usize>,
   },
   /// A later call taking a pointer into the value, which completes a key
   /// whose call took none.
   SerValue { ptr: Ptr, callee: Option<usize> },
   SerVariant {
      ty:      String,
      index:   u64,
      variant: String,
      /// The newtype payload, or the field count of a struct or tuple variant.
      payload: Payload,
      callee:  Option<usize>,
   },
   Debug {
      name:   String,
      tuple:  bool,
      fields: Vec<DebugField>,
   },
   /// `deserialize_struct(de, "Name", &FIELDS)` or `deserialize_enum(de,
   /// "Name", &VARIANTS)`: a name, then a static `[&str]`.
   DeTable { name: String, entries: Vec<String> },
   /// A call taking one name-like string and nothing else: `write_str(f,
   /// "Name")`, a unit variant beside [`Event::Debug`]s, or
   /// `serialize_key(state, "key")` before a [`Event::SerValue`].
   Str { name: String },
}

#[derive(Clone, Copy, Debug)]
pub enum Payload {
   Unit,
   Newtype(Option<Ptr>),
   Fields(u64),
}

pub struct Facts {
   pub func:   usize,
   pub events: Vec<Event>,
   /// Each event's first argument: the formatter for Debug's calls.
   pub recv:   Vec<Val>,
}

/// The facts of every function with any event, on all cores.
pub fn all(ix: &Index<'_>) -> Vec<Facts> {
   let funcs = ix.heads(0, |_| true).into_iter().collect::<Vec<Func<'_>>>();
   let threads = std::thread::available_parallelism().map_or(1, usize::from);
   let chunk = funcs.len().div_ceil(threads * 8).max(1);
   let next = std::sync::atomic::AtomicUsize::new(0);
   let mut found = std::thread::scope(|scope| {
      let handles = (0..threads)
         .map(|_| {
            scope.spawn(|| {
               let mut out = Vec::new();
               loop {
                  let at = next.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed);
                  let Some(part) = funcs.get(at..funcs.len().min(at + chunk)) else {
                     break;
                  };
                  out.extend(part.iter().filter_map(|func| facts(ix, func)));
               }
               out
            })
         })
         .collect::<Vec<_>>();
      handles
         .into_iter()
         .flat_map(|handle| handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
         .collect::<Vec<Facts>>()
   });
   found.sort_unstable_by_key(|facts| facts.func);
   found
}

pub fn facts(ix: &Index<'_>, func: &Func<'_>) -> Option<Facts> {
   let (mut events, mut recv) = (Vec::new(), Vec::new());
   flow::walk(ix, func, |call, slot| {
      if let Some(found) = event(ix, call, slot) {
         events.push(found);
         recv.push(call.args[0]);
      }
   });
   events.iter().any(|event| !matches!(event, Event::Str { .. } | Event::SerValue { .. })).then(
      || {
         Facts {
            func: func.start,
            events,
            recv,
         }
      },
   )
}

fn event(ix: &Index<'_>, call: &Call, slot: &dyn Fn(isize) -> Val) -> Option<Event> {
   let args = &call.args;
   // `debug_struct_fields_finish` opens like a deserialize table.
   if let Some(name) = text(ix, args[1], args[2])
      && let Some(event) = debug(ix, &name, args, slot)
   {
      return Some(event);
   }
   if let Some(event) = (0..4).find_map(|at| de_table(ix, &args[at..at + 4])) {
      return Some(event);
   }
   let Some(name) = text(ix, args[1], args[2]) else {
      return args[1..4].iter().find_map(|&arg| pointer(arg, slot)).map(|ptr| {
         Event::SerValue {
            ptr,
            callee: call.target,
         }
      });
   };
   let ptr = |val: Val| pointer(val, slot);
   // A variant: the enum's name, the index, then the variant's name.
   if let (Val::Imm(index), Some(variant)) = (args[3], text(ix, args[4], args[5]))
      && index < 0x1_0000
      && is_type(&name)
   {
      let payload = match args[6] {
         Val::Imm(count) if count < 0x1000 => Payload::Fields(count),
         val => ptr(val).map_or(Payload::Unit, |ptr| Payload::Newtype(Some(ptr))),
      };
      return Some(Event::SerVariant {
         ty: name,
         index,
         variant,
         payload,
         callee: call.target,
      });
   }
   let field = ptr(args[3]);
   if field.is_none()
      && is_type(&name)
      && matches!(args[3], Val::Imm(..0x1000) | Val::Unknown)
      && args[4..].iter().all(|arg| text_ptr(ix, *arg).is_none())
   {
      return Some(Event::SerName { name });
   }
   if !is_key(&name) {
      return None;
   }
   // `write_str(f, "Name")` takes nothing past the string.
   if field.is_none() && args[3] == Val::Unknown && call.args[4..].iter().all(|arg| *arg == Val::Unknown)
   {
      return Some(Event::Str { name });
   }
   Some(Event::SerField {
      key:    name,
      ptr:    field,
      callee: call.target,
   })
}

/// `("Name", len, &TABLE, n)` with `TABLE` holding `n` names.
fn de_table(ix: &Index<'_>, args: &[Val]) -> Option<Event> {
   let (Val::Addr(table), Val::Imm(count)) = (args[2], args[3]) else {
      return None;
   };
   if !(1..=512).contains(&count) {
      return None;
   }
   let name = text(ix, args[0], args[1]).filter(|name| is_type(name))?;
   let width = ix.image.pointer_width;
   let entries = (0..count as usize)
      .map(|index| {
         let at = table + index * 2 * width;
         text(
            ix,
            Val::Addr(ix.image.read_usize(at)?),
            Val::Imm(ix.image.read_usize(at + width)? as u64),
         )
      })
      .collect::<Option<Vec<String>>>()?;
   Some(Event::DeTable { name, entries })
}

fn debug(
   ix: &Index<'_>,
   name: &str,
   args: &[Val; MAX_ARGS],
   slot: &dyn Fn(isize) -> Val,
) -> Option<Event> {
   if !is_type(name) {
      return None;
   }
   let ptr = |val: Val| pointer(val, slot);
   let done = |tuple, fields: Vec<DebugField>| {
      (!fields.is_empty()).then(|| {
         Event::Debug {
            name: name.to_owned(),
            tuple,
            fields,
         }
      })
   };
   // `debug_struct_fields_finish(f, name, &NAMES, n, &values, n)`.
   if let (Val::Addr(names), Val::Imm(count), values, Val::Imm(again)) =
      (args[3], args[4], args[5], args[6])
      && count == again
      && (1..=512).contains(&count)
   {
      let mut fields = Vec::new();
      for index in 0..count as usize {
         let width = ix.image.pointer_width;
         let at = names + index * 2 * width;
         let field = text(
            ix,
            Val::Addr(ix.image.read_usize(at)?),
            Val::Imm(ix.image.read_usize(at + width)? as u64),
         )?;
         let (value, table) = pair(values, index, slot)?;
         fields.push(DebugField {
            name:   Some(field),
            ptr:    ptr(value),
            vtable: vtable(ix, table)?,
         });
      }
      return done(false, fields);
   }
   // `debug_tuple_fields_finish(f, name, &values, n)`.
   if let (values @ Val::Stack(_), Val::Imm(count)) = (args[3], args[4])
      && (1..=64).contains(&count)
      && let Some(fields) = (0..count as usize)
         .map(|index| {
            let (value, table) = pair(values, index, slot)?;
            Some(DebugField {
               name:   None,
               ptr:    ptr(value),
               vtable: vtable(ix, table)?,
            })
         })
         .collect::<Option<Vec<_>>>()
   {
      return done(true, fields);
   }
   // `debug_struct_field{N}_finish`: (name, len, value, vtable) per field.
   let mut fields = Vec::new();
   for quad in args[3..].chunks_exact(4) {
      let (Some(field), Some(table)) = (text(ix, quad[0], quad[1]), vtable(ix, quad[3])) else {
         break;
      };
      fields.push(DebugField {
         name:   Some(field),
         ptr:    ptr(quad[2]),
         vtable: table,
      });
   }
   if !fields.is_empty() {
      return done(false, fields);
   }
   // `debug_tuple_field{N}_finish`: (value, vtable) per field.
   for pair in args[3..].chunks_exact(2) {
      let Some(table) = vtable(ix, pair[1]) else {
         break;
      };
      fields.push(DebugField {
         name:   None,
         ptr:    ptr(pair[0]),
         vtable: table,
      });
   }
   done(true, fields)
}

/// Element `index` of a `[&dyn Debug]` at `values`, on the stack or in data.
fn pair(values: Val, index: usize, slot: &dyn Fn(isize) -> Val) -> Option<(Val, Val)> {
   match values {
      Val::Stack(at) => {
         let at = at + 16 * index as isize;
         Some((slot(at), slot(at + 8)))
      },
      _ => None,
   }
}

fn pointer(val: Val, slot: &dyn Fn(isize) -> Val) -> Option<Ptr> {
   let direct = |val: Val| {
      match val {
         Val::Arg { arg, off } => Some((Base::Arg(arg), off)),
         Val::Loaded { arg, path, off } => Some((Base::Loaded(arg, path), off)),
         _ => None,
      }
   };
   if let Some((base, off)) = direct(val) {
      return Some(Ptr {
         base,
         off,
         indirect: false,
      });
   }
   let Val::Stack(at) = val else {
      return None;
   };
   direct(slot(at)).map(|(base, off)| {
      Ptr {
         base,
         off,
         indirect: true,
      }
   })
}

/// A Debug vtable: drop glue or null, a size, a power-of-two alignment, then
/// `fmt`.
pub fn vtable(ix: &Index<'_>, val: Val) -> Option<Vtable> {
   let Val::Addr(addr) = val else {
      return None;
   };
   if ix.image.is_code(addr) {
      return None;
   }
   let width = ix.image.pointer_width;
   let drop = ix.image.read_usize(addr)?;
   let size = ix.image.read_usize(addr + width)?;
   let align = ix.image.read_usize(addr + 2 * width)?;
   let fmt = ix.image.read_usize(addr + 3 * width)?;
   (
      (drop == 0 || ix.image.is_code(drop))
         && size < 1 << 24
         && align.is_power_of_two()
         && align <= 4096
         && ix.image.is_code(fmt)
   )
   .then_some(Vtable { addr, size, fmt })
}

/// The string at `ptr` of `len` bytes, when both are constants and it reads
/// as a name.
fn text(ix: &Index<'_>, ptr: Val, len: Val) -> Option<String> {
   let (Val::Addr(ptr), Val::Imm(len)) = (ptr, len) else {
      return None;
   };
   if !(1..=80).contains(&len) || ix.image.is_code(ptr) {
      return None;
   }
   let bytes = ix.image.read(ptr, len as usize)?;
   let text = std::str::from_utf8(bytes).ok()?;
   is_key(text).then(|| text.to_owned())
}

/// Whether `val` points at a name-like string, for telling Debug's
/// `(name, len)` pairs apart from a lone `&str`.
fn text_ptr(ix: &Index<'_>, val: Val) -> Option<()> {
   let Val::Addr(ptr) = val else {
      return None;
   };
   (!ix.image.is_code(ptr) && ix.image.read(ptr, 1).is_some_and(|b| b[0].is_ascii_alphabetic()))
      .then_some(())
}

/// A Rust type or variant name.
pub fn is_type(text: &str) -> bool {
   text.as_bytes()[0].is_ascii_uppercase()
      && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// A field name or a serde key, `rename`d ones included.
fn is_key(text: &str) -> bool {
   let first = text.as_bytes()[0];
   (first.is_ascii_alphabetic() || matches!(first, b'_' | b'$' | b'@'))
      && text
         .bytes()
         .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'$' | b'@' | b'.' | b'#'))
}
