//! Register and stack-slot values through a function, walked forward once, and
//! the arguments each call receives.
//!
//! `phoenix_sigs::index::flow::walk` tracks constants, addresses and the stack,
//! but not "argument register at entry plus an offset", which is what
//! `&self.field` is, and it keeps no stack slots, which Win64 passes every
//! argument past the fourth through. This walk adds both.
//!
//! Registers meet at branch targets as in Sunbird's walk. Stack slots are kept
//! in program order with the last store winning, ignoring control flow. A
//! callee owns its stack arguments, so a call reads only slots stored since the
//! previous call or the previous block end, which keeps one match arm's
//! arguments out of the next arm's call.

use std::collections::HashMap;

use phoenix_sigs::index::{
   Func,
   Index,
   Isa,
   Native,
   Op,
   Step,
   Value,
};

/// The most arguments a call reports: `debug_struct_field5_finish` takes 23.
pub const MAX_ARGS: usize = 24;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Val {
   #[default]
   Unknown,
   Imm(u64),
   Addr(usize),
   /// The stack pointer at entry plus this.
   Stack(isize),
   /// What argument `arg` held at entry, plus `off`.
   Arg { arg: u8, off: isize },
   /// The word at `path` from argument `arg`, plus `off`: `self` when a
   /// function takes `&&T`, as `<&T as Debug>::fmt` with `T`'s inlined does.
   Loaded { arg: u8, path: Path, off: isize },
}

/// Up to three loads: the offset of each, from the argument or the previous
/// load's result.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Path {
   pub at:  [i32; 3],
   pub len: u8,
}

impl Path {
   fn then(self, at: isize) -> Option<Self> {
      let mut next = self;
      *next.at.get_mut(usize::from(self.len))? = i32::try_from(at).ok()?;
      next.len += 1;
      Some(next)
   }
}

impl Val {
   const fn offset(self, by: isize) -> Self {
      match self {
         Self::Stack(at) => Self::Stack(at + by),
         Self::Addr(at) => Self::Addr(at.wrapping_add_signed(by)),
         Self::Arg { arg, off } => Self::Arg { arg, off: off + by },
         Self::Loaded { arg, path, off } => Self::Loaded { arg, path, off: off + by },
         Self::Unknown | Self::Imm(_) => Self::Unknown,
      }
   }
}

type Regs = [Val; 32];

/// A call or tail jump with what its arguments held.
#[derive(Clone, Copy, Debug)]
pub struct Call {
   /// `None` for a call through a register.
   pub target: Option<usize>,
   pub args:   [Val; MAX_ARGS],
}

/// Whether `step` calls out, through `Op::Call` or a register.
const fn calls(step: &Step) -> bool {
   matches!(step.op, Op::Call(_))
      || matches!(step.native, Native::X86(iced_x86::Mnemonic::Call))
      || matches!(
         step.native,
         Native::Arm64(phoenix_hook::arm64::Insn::Blr { .. })
      )
}

/// A jump through a register or table, which [`Op`] leaves as [`Op::Other`].
const fn jumps_away(step: &Step) -> bool {
   matches!(
      step.native,
      Native::X86(iced_x86::Mnemonic::Jmp) | Native::Arm64(phoenix_hook::arm64::Insn::Br { .. })
   )
}

/// Where argument `index` sits relative to the stack pointer at the call or
/// jump, past the ones passed in registers.
fn stack_arg(isa: Isa, index: usize, tail: bool) -> Option<isize> {
   let (regs, shadow) = match isa {
      Isa::X86_64 { win64: true } => (4, 0x20),
      Isa::X86_64 { win64: false } => (6, 0),
      Isa::Aarch64 => (8, 0),
      Isa::Thumb2 => return None,
   };
   let index = isize::try_from(index.checked_sub(regs)?).ok()?;
   // A jump leaves no return address, so the callee's slots sit one word up.
   let ret = if tail && matches!(isa, Isa::X86_64 { .. }) { 8 } else { 0 };
   Some(shadow + ret + 8 * index)
}

/// Walks `func`, calling `visit(call, slot)` at each call and tail jump, where
/// `slot(at)` reads the stack slot at entry `sp + at` as last stored.
pub fn walk(ix: &Index<'_>, func: &Func<'_>, mut visit: impl FnMut(&Call, &dyn Fn(isize) -> Val)) {
   let isa = ix.isa;
   // arm64 outlines repeated sequences, argument setup among them, into stubs.
   let steps = if isa == Isa::Aarch64 { func.flat_steps() } else { func.steps() };
   let sp = usize::from(isa.sp());
   let mut regs: Regs = [Val::Unknown; 32];
   for index in 0..8 {
      if let Some(reg) = isa.arg(index) {
         regs[usize::from(reg)] = Val::Arg {
            arg: index as u8,
            off: 0,
         };
      }
   }
   regs[sp] = Val::Stack(0);
   // Each slot's value and the epoch it was stored in.
   let mut slots = HashMap::<isize, (Val, u32)>::new();
   let mut epoch = 0_u32;
   let mut incoming = HashMap::<usize, Regs>::new();
   let mut ended = false;
   // The registers at the last jump through a table: a block nothing falls
   // or branches into is one of its arms.
   let mut dispatch = None::<Regs>;
   for step in &steps {
      if ended {
         epoch += 1;
      }
      if let Some(joined) = incoming.remove(&step.at) {
         if ended {
            regs = joined;
         } else {
            meet(&mut regs, &joined);
         }
      } else if ended && let Some(table) = dispatch {
         regs = table;
      }
      ended = false;

      let tail = matches!(step.op, Op::Jump(target) if !(func.start..func.end).contains(&target));
      if calls(step) || tail {
         let target = match step.op {
            Op::Call(target) | Op::Jump(target) => Some(target),
            _ => None,
         };
         let mut args = [Val::Unknown; MAX_ARGS];
         for (index, arg) in args.iter_mut().enumerate() {
            *arg = match isa.arg(index) {
               Some(reg) => regs[usize::from(reg)],
               None => {
                  match (regs[sp], stack_arg(isa, index, tail)) {
                     (Val::Stack(at), Some(by)) => {
                        match slots.get(&(at + by)) {
                           Some(&(val, stored)) if stored == epoch => val,
                           _ => Val::Unknown,
                        }
                     },
                     _ => Val::Unknown,
                  }
               },
            };
         }
         let call = Call {
            target,
            args,
         };
         visit(&call, &|at| slots.get(&at).map_or(Val::Unknown, |&(val, _)| val));
      }

      let before = regs;
      for (reg, val) in regs.iter_mut().enumerate() {
         if step.writes & 1 << reg != 0 {
            *val = Val::Unknown;
         }
      }
      let of = |reg: u8| before[usize::from(reg)];
      let slot_of = |base: u8, offset: isize| {
         match of(base) {
            Val::Stack(at) => Some(at + offset),
            _ => None,
         }
      };
      match step.op {
         Op::Addr { reg, target } => regs[usize::from(reg)] = Val::Addr(target),
         Op::Imm { reg, value } => regs[usize::from(reg)] = Val::Imm(value),
         Op::Move { dst, src } => regs[usize::from(dst)] = of(src),
         Op::Offset { reg, base, offset } => regs[usize::from(reg)] = of(base).offset(offset),
         Op::Load {
            reg,
            base,
            offset,
            size,
         } => {
            regs[usize::from(reg)] = match (slot_of(base, offset), of(base)) {
               (Some(at), _) if size == 8 => slots.get(&at).map_or(Val::Unknown, |&(val, _)| val),
               (None, Val::Arg { arg, off }) if size == 8 => {
                  Path::default().then(off + offset).map_or(Val::Unknown, |path| {
                     Val::Loaded { arg, path, off: 0 }
                  })
               },
               (None, Val::Loaded { arg, path, off }) if size == 8 => {
                  path.then(off + offset).map_or(Val::Unknown, |path| {
                     Val::Loaded { arg, path, off: 0 }
                  })
               },
               _ => Val::Unknown,
            };
         },
         Op::LoadPair {
            regs: [first, second],
            base,
            offset,
            size,
         } => {
            for (reg, by) in [(first, 0), (second, isize::from(size))] {
               regs[usize::from(reg)] = match slot_of(base, offset + by) {
                  Some(at) if size == 8 => slots.get(&at).map_or(Val::Unknown, |&(val, _)| val),
                  _ => Val::Unknown,
               };
            }
         },
         Op::Store {
            value,
            base,
            offset,
            size,
         } => {
            if let Some(at) = slot_of(base, offset) {
               let stored = match value {
                  Value::Imm(imm) => Val::Imm(imm),
                  Value::Reg(reg) if size == 8 => of(reg),
                  Value::Reg(reg) if isa.zero() == Some(reg) => Val::Imm(0),
                  Value::Reg(_) => Val::Unknown,
               };
               slots.insert(at, (stored, epoch));
            }
         },
         Op::StorePair {
            values,
            base,
            offset,
            size,
         } => {
            for (reg, by) in values.into_iter().zip([0, isize::from(size)]) {
               if let Some(at) = slot_of(base, offset + by) {
                  let stored = if isa.zero() == Some(reg) {
                     Val::Imm(0)
                  } else if size == 8 {
                     of(reg)
                  } else {
                     Val::Unknown
                  };
                  slots.insert(at, (stored, epoch));
               }
            }
         },
         Op::Branch(target) => {
            incoming
               .entry(target)
               .and_modify(|joined| meet(joined, &regs))
               .or_insert(regs);
         },
         Op::Jump(target) => {
            incoming
               .entry(target)
               .and_modify(|joined| meet(joined, &regs))
               .or_insert(regs);
            ended = true;
         },
         Op::Ret => ended = true,
         Op::Other if jumps_away(step) => {
            dispatch = Some(regs);
            ended = true;
         },
         _ => {},
      }
      // System V callers push stack arguments.
      if let (Some(pushed), Val::Stack(at)) = (pushed(ix, step, &before), before[sp]) {
         slots.insert(at - 8, (pushed, epoch));
      }
      if calls(step) {
         epoch += 1;
         for (reg, val) in regs.iter_mut().enumerate() {
            if isa.caller_saved() & 1 << reg != 0 {
               *val = Val::Unknown;
            }
         }
      }
      if let Some((reg, by)) = step.writeback {
         regs[usize::from(reg)] = before[usize::from(reg)].offset(by);
      }
   }
}

/// What an x86 `push` stores.
fn pushed(ix: &Index<'_>, step: &Step, regs: &Regs) -> Option<Val> {
   use iced_x86::{
      Decoder,
      DecoderOptions,
      OpKind,
   };
   if !matches!(step.native, Native::X86(iced_x86::Mnemonic::Push)) {
      return None;
   }
   let bytes = ix.image.read(step.at, usize::from(step.len))?;
   let insn = Decoder::with_ip(64, bytes, step.at as u64, DecoderOptions::NONE).decode();
   Some(match insn.op0_kind() {
      OpKind::Register => {
         let full = insn.op0_register().full_register();
         if full.is_gpr64() { regs[full.number()] } else { Val::Unknown }
      },
      OpKind::Immediate8to64 | OpKind::Immediate32to64 => Val::Imm(insn.immediate(0)),
      _ => Val::Unknown,
   })
}

fn meet(into: &mut Regs, other: &Regs) {
   for (mine, theirs) in into.iter_mut().zip(other) {
      if mine != theirs {
         *mine = Val::Unknown;
      }
   }
}
