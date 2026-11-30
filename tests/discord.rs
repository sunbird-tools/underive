//! Runs `underive` on the Discord builds this was made against and checks
//! offsets Sunbird's locators confirm independently. A missing binary skips
//! its check, so this passes on machines without them.

use std::{
   path::PathBuf,
   process::Command,
};

use serde_json::Value;

fn types(binary: &PathBuf, name: &str) -> Option<Vec<Value>> {
   if !binary.exists() {
      eprintln!("skipped: {} not found", binary.display());
      return None;
   }
   let out = std::env::temp_dir().join(format!("underive-test-{name}-{}.json", std::process::id()));
   let status = Command::new(env!("CARGO_BIN_EXE_underive"))
      .arg(binary)
      .args(["--type", name, "--json"])
      .arg(&out)
      .status()
      .expect("runs underive");
   assert!(status.success());
   let json = serde_json::from_slice(&std::fs::read(&out).expect("reads output")).expect("json");
   std::fs::remove_file(&out).ok();
   Some(json)
}

fn field<'a>(ty: &'a Value, name: &str) -> &'a Value {
   ty["fields"]
      .as_array()
      .and_then(|fields| fields.iter().find(|f| f["name"] == name))
      .unwrap_or_else(|| panic!("no field {name} in {}", ty["name"]))
}

fn windows() -> PathBuf {
   std::env::var_os("UNDERIVE_WINDOWS").map_or_else(
      || {
         PathBuf::from(std::env::var_os("LOCALAPPDATA").unwrap_or_default())
            .join(r"DiscordPhoenix\app\Discord.exe")
      },
      PathBuf::from,
   )
}

fn linux() -> PathBuf {
   std::env::var_os("UNDERIVE_LINUX")
      .map_or_else(|| PathBuf::from(r"E:\phoenix-build\linux-recon\discord-phoenix-2233"), PathBuf::from)
}

/// `message_row` in Sunbird reads the live message's id at `+0x1d8`.
#[test]
fn message_id_matches_sunbird() {
   for binary in [windows(), linux()] {
      let Some(found) = types(&binary, "Message") else {
         continue;
      };
      let message = found
         .iter()
         .find(|ty| ty["fields"].as_array().is_some_and(|f| f.len() > 40))
         .expect("the gateway Message");
      assert_eq!(field(message, "id")["offset"], 0x1d8);
      assert_eq!(field(message, "channel_id")["offset"], 0x1e0);
   }
}

/// serde's wire key and Debug's Rust name for one field, merged by offset.
#[test]
fn rename_merges_by_offset() {
   for binary in [windows(), linux()] {
      let Some(found) = types(&binary, "MessageActivity") else {
         continue;
      };
      let activity = found
         .iter()
         .find(|ty| ty["sources"].as_array().is_some_and(|s| s.len() >= 2))
         .expect("a merged MessageActivity");
      let kind = field(activity, "kind");
      assert_eq!(kind["wire"], "type");
      assert_eq!(kind["offset"], 0x48);
      assert_eq!(kind["size"], 1);
   }
}

#[test]
fn leaf_types_and_sizes() {
   let Some(found) = types(&windows(), "VoiceState") else {
      return;
   };
   let voice = found
      .iter()
      .find(|ty| ty["sources"].as_array().is_some_and(|s| s.len() == 3))
      .expect("VoiceState from all three derives");
   let session = field(voice, "session_id");
   assert_eq!((session["offset"].as_u64(), session["ty"].as_str()), (Some(0x30), Some("String")));
   assert_eq!(field(voice, "deaf")["ty"], "bool");
   assert_eq!(field(voice, "guild_id")["ty"], "Option<u64/i64>");
}

/// Android's `Message` serializer passes no name and has no Debug impl, so
/// its name comes from the Windows scan through `--names`.
#[test]
fn android_message_named_from_desktop() {
   let android = std::env::var_os("UNDERIVE_ANDROID").map_or_else(
      || {
         PathBuf::from(std::env::var_os("USERPROFILE").unwrap_or_default())
            .join(r"Desktop\secresearch\discord\discordapk\356207\liblibdiscord_wasm_host.so")
      },
      PathBuf::from,
   );
   if !android.exists() || !windows().exists() {
      eprintln!("skipped: needs both the Android library and the Windows binary");
      return;
   }
   let reference = std::env::temp_dir().join(format!("underive-test-names-{}.json", std::process::id()));
   let status = Command::new(env!("CARGO_BIN_EXE_underive")).arg(windows()).arg("--json").arg(&reference).status();
   assert!(status.expect("runs underive").success());
   let out = std::env::temp_dir().join(format!("underive-test-android-{}.json", std::process::id()));
   let status = Command::new(env!("CARGO_BIN_EXE_underive"))
      .arg(&android)
      .args(["--type", "Message", "--names"])
      .arg(&reference)
      .arg("--json")
      .arg(&out)
      .status();
   assert!(status.expect("runs underive").success());
   let found: Vec<Value> = serde_json::from_slice(&std::fs::read(&out).expect("reads output")).expect("json");
   std::fs::remove_file(&out).ok();
   std::fs::remove_file(&reference).ok();
   let message = found
      .iter()
      .find(|ty| ty["fields"].as_array().is_some_and(|f| f.len() > 40))
      .expect("the gateway Message");
   assert!(message["sources"].as_array().is_some_and(|s| s.iter().any(|s| s == "reference")));
   assert_eq!(field(message, "id")["offset"], 0x1d8);
   assert_eq!(field(message, "channel_id")["offset"], 0x1e0);
}
