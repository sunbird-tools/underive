# Windows GNU build, as Sunbird's AGENTS.md describes: Git's MinGW gcc 12 can't
# link host build scripts, so its bin goes after wintools (dlltool, as).
$gccLibs = 'C:\Program Files\Git\mingw64\libexec\gcc\x86_64-w64-mingw32\12.2.0'
$base = ($env:PATH -split ';' | Where-Object { $_ -notlike '*\MinGW\bin*' }) -join ';'
$env:PATH = "E:\phoenix-build\wintools;C:\Program Files\Git\mingw64\bin;$gccLibs;$base"
$env:AR_x86_64_pc_windows_gnu = 'C:\Program Files\LLVM\bin\llvm-ar.exe'
$env:CARGO_TARGET_DIR = 'E:\phoenix-build\structscan-target'
cargo +stable-x86_64-pc-windows-gnu $(if ($args.Count -gt 0 -and $args[0] -in "clippy","test") { $args } else { @("build", "--release") + $args })
