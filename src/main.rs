//! `structscan <binary> [--json out.json] [--type Name]`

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
   Ok(())
}
