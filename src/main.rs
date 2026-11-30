//! `underive <binary | setup.exe> [--entry Discord.exe] [--json out.json] [--rust out.rs] [--type Name] [--names other.json]`
//!
//! Recovers Rust struct and enum shapes from a stripped binary by reading the
//! code serde's and `#[derive(Debug)]`'s derives generate.

#![allow(
   clippy::cast_possible_truncation,
   clippy::cast_possible_wrap,
   clippy::cast_sign_loss,
   reason = "offsets and counts read from the binary are range-checked before each cast"
)]
#![allow(clippy::too_many_lines, reason = "each pass over a function's events is one loop")]
#![allow(clippy::option_if_let_else, reason = "the if-let forms read better here")]
#![allow(clippy::type_complexity, reason = "short-lived tuples inside one function")]

mod flow;
mod leaf;
mod model;
mod rust;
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

const USAGE: &str = "usage: underive <binary | setup.exe> [--entry Discord.exe] [--json out.json] \
                     [--rust out.rs] [--type Name] [--names other.json]";

fn main() -> misstep::Result<()> {
   misstep::install_panic_hook();
   let args = env::args().skip(1).collect::<Vec<String>>();
   let path = args.first().context(USAGE)?;
   let started = Instant::now();
   let mut data = fs::read(path).with_context(|| format!("reading {path}"))?;
   let entry = flag(&args, "--entry").unwrap_or("Discord.exe");
   if let Some(inner) = unpack(&data, entry)? {
      eprintln!("{path}: scanning the {entry} it carries ({} bytes)", inner.len());
      data = inner;
   }
   let mut parsed = BinaryFile::parse(path, &data)?;
   if let BinaryFile::Elf(elf) = &mut parsed {
      code_only(&mut elf.image);
   }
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
   if !matches!(isa, Isa::X86_64 { .. }) {
      eprintln!("warning: only x86-64 is checked; arm64 offsets mostly hold, type guesses do not");
   }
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
      for event in scan::facts(&ix, &func).map_or_default(|facts| facts.events) {
         println!("{event:?}");
      }
      return Ok(());
   }
   let facts = scan::all(&ix);
   eprintln!("{} functions with events, scanned in {:.1?}", facts.len(), started.elapsed());
   let reference = match flag(&args, "--names") {
      Some(other) => names(other)?,
      None => Vec::new(),
   };
   let mut types = model::build(&ix, &facts, &reference);
   eprintln!("{} types, built in {:.1?}", types.len(), started.elapsed());
   if let Some(name) = flag(&args, "--type") {
      types.retain(|ty| ty.name == name);
   }
   let (json, rust) = (flag(&args, "--json"), flag(&args, "--rust"));
   if let Some(out) = json {
      fs::write(out, serde_json::to_vec_pretty(&types)?).with_context(|| format!("writing {out}"))?;
   }
   if let Some(out) = rust {
      let source = std::path::Path::new(path)
         .file_name()
         .map_or_else(|| path.clone(), |name| name.to_string_lossy().into_owned());
      fs::write(out, rust::render(&types, &source)).with_context(|| format!("writing {out}"))?;
   }
   if json.is_none() && rust.is_none() {
      for ty in &types {
         print(ty);
      }
   }
   Ok(())
}

/// Each struct in another build's `--json` output with its wire keys at their
/// offsets.
fn names(path: &str) -> misstep::Result<Vec<model::Reference>> {
   let json: serde_json::Value =
      serde_json::from_slice(&fs::read(path).with_context(|| format!("reading {path}"))?)?;
   let types = json.as_array().context("--names wants underive's --json output")?;
   Ok(types
      .iter()
      .filter(|ty| ty["kind"] == "struct")
      .filter_map(|ty| {
         let fields = ty["fields"]
            .as_array()?
            .iter()
            .filter_map(|f| {
               let key = f["wire"].as_str().or_else(|| f["name"].as_str())?;
               Some((key.to_owned(), usize::try_from(f["offset"].as_u64()?).ok()?))
            })
            .collect::<Vec<_>>();
         let name = ty["name"].as_str()?.to_owned();
         (!fields.is_empty()).then_some((name, fields))
      })
      .collect())
}

fn flag<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
   let at = args.iter().position(|arg| arg == name)?;
   args.get(at + 1).map(String::as_str)
}

fn sources(set: &std::collections::BTreeSet<model::Source>) -> String {
   set.iter().map(|s| format!("{s:?}").to_lowercase()).collect::<Vec<_>>().join(",")
}

fn print(ty: &model::Type) {
   let kind = match ty.kind {
      model::Kind::Struct => "struct",
      model::Kind::Enum => "enum",
   };
   println!(
      "{kind} {}  [{}]  fns {}",
      ty.name,
      sources(&ty.sources),
      ty.functions.join(" ")
   );
   let row = |indent: &str, f: &model::Field| {
      let at = f.offset.map_or_else(|| "?".to_owned(), |o| format!("+{o:#x}"));
      let size = match (f.size, f.max_size) {
         (Some(size), _) => format!("{size}"),
         (None, Some(most)) => format!("<={most}"),
         (None, None) => "?".to_owned(),
      };
      let wire = f.wire.as_ref().map_or_else(String::new, |w| format!(" (wire \"{w}\")"));
      println!(
         "{indent}{at:>8}  {:<28} {:<40} {size:>6}  {}",
         format!("{}{wire}", f.name),
         f.ty.as_deref().unwrap_or("?"),
         sources(&f.sources)
      );
   };
   for f in &ty.fields {
      row("  ", f);
   }
   for v in &ty.variants {
      let index = v.index.map_or_else(String::new, |i| format!(" = {i}"));
      println!("    {}{index}  [{}]", v.name, sources(&v.sources));
      for f in &v.fields {
         row("      ", f);
      }
   }
   for gap in &ty.gaps {
      println!("  unknown bytes +{:#x}..+{:#x} ({})", gap.start, gap.end, gap.end - gap.start);
   }
}

/// Marks code as starting at the first function the unwind table lists.
/// Android's lld maps `.rodata` into the executable segment ahead of `.text`,
/// where every string would otherwise read as code and fail as a name.
/// `.plt` after `.text` has no unwind entries, so the end stays.
fn code_only(image: &mut phoenix_hook::image::Image<'_>) {
   let Some(&(lo, _)) = image.functions().first() else {
      return;
   };
   let mut split = Vec::with_capacity(image.segments.len() + 1);
   for segment in std::mem::take(&mut image.segments) {
      if !segment.executable || !segment.contains(lo) || segment.addr == lo {
         split.push(segment);
         continue;
      }
      let cut = lo - segment.addr;
      for (executable, bytes) in [(false, &segment.bytes[..cut]), (true, &segment.bytes[cut..])] {
         split.push(phoenix_hook::image::Segment {
            addr: if executable { lo } else { segment.addr },
            bytes: std::borrow::Cow::Owned(bytes.to_vec()),
            executable,
            writable: segment.writable,
         });
      }
   }
   image.segments = split;
}

/// The `entry` a setup executable carries in the zip appended to it, or
/// `None` for a file with no such zip or entry.
fn unpack(data: &[u8], entry: &str) -> misstep::Result<Option<Vec<u8>>> {
   let Ok(mut archive) = zip::ZipArchive::new(std::io::Cursor::new(data)) else {
      return Ok(None);
   };
   let Ok(mut file) = archive.by_name(entry) else {
      return Ok(None);
   };
   let mut inner = Vec::with_capacity(usize::try_from(file.size()).unwrap_or_default());
   std::io::Read::read_to_end(&mut file, &mut inner).with_context(|| format!("unpacking {entry}"))?;
   Ok(Some(inner))
}
