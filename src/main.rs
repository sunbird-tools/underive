//! `structscan <binary> [--json out.json] [--type Name]`

mod flow;
mod scan;

use std::{
   env,
   fs,
   time::Instant,
};

use misstep::{
   OptionExt,
   ResultExt,
};
use phoenix_sigs::{
   file::{
      BinaryFile,
      Machine,
   },
   index::{
      Index,
      Isa,
   },
};

const USAGE: &str = "usage: structscan <binary> [--json out.json] [--type Name]";

fn main() -> misstep::Result<()> {
   misstep::install_panic_hook();
   let args = env::args().skip(1).collect::<Vec<String>>();
   let path = args.first().context(USAGE)?;
   let started = Instant::now();
   let data = fs::read(path).with_context(|| format!("reading {path}"))?;
   let parsed = BinaryFile::parse(path, &data)?;
   let image = parsed.image();
   let isa = match parsed.machine() {
      Machine::X86_64 => {
         Isa::X86_64 {
            win64: image.pdata.is_some(),
         }
      },
      Machine::Aarch64 => Isa::Aarch64,
      Machine::Arm => Isa::Thumb2,
   };
   let ix = Index::new(image, isa);
   ix.warm();
   eprintln!(
      "{} functions, {} strs, indexed in {:.1?}",
      ix.function_count(),
      ix.strs().len(),
      started.elapsed()
   );
   if let Some(at) = flag(&args, "--facts") {
      let at = usize::from_str_radix(at.trim_start_matches("0x"), 16).context(USAGE)?;
      let base = image.pdata.map_or(0, |(base, ..)| base);
      let at = if at < base { base + at } else { at };
      let func = ix.function(at).context("no function there")?;
      for event in scan::facts(&ix, &func).map(|facts| facts.events).unwrap_or_default() {
         println!("{event:?}");
      }
      return Ok(());
   }
   let facts = scan::all(&ix);
   eprintln!("{} functions with events, scanned in {:.1?}", facts.len(), started.elapsed());
   Ok(())
}

fn flag<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
   let at = args.iter().position(|arg| arg == name)?;
   args.get(at + 1).map(String::as_str)
}
