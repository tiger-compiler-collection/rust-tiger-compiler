// SPDX-License-Identifier: LicenseRef-MITNC-1.0

use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;
use tiger_install::{TARGETS, default_build, default_prefix, install};

/// Build the runtime of each target and install it.
#[derive(Parser)]
#[command(bin_name = "cargo tiger-install")]
struct Args {
    /// The targets [default: all of them].
    targets: Vec<String>,

    /// Where to install [default: `tiger-runtime-rust`, next to the
    /// workspace].
    #[arg(long, value_name = "DIR")]
    prefix: Option<PathBuf>,
}

fn main() -> ExitCode {
    let Args { targets, prefix } = Args::parse();
    let prefix = prefix.unwrap_or_else(default_prefix);
    let mut targets: Vec<&str> = targets.iter().map(String::as_str).collect();
    if targets.is_empty() {
        targets = TARGETS.to_vec();
    }
    if let Some(t) = targets.iter().find(|t| !TARGETS.contains(t)) {
        let all = TARGETS.join(", ");
        eprintln!("tiger-install: no runtime for {t}; the targets: {all}");
        return ExitCode::FAILURE;
    }
    for t in targets {
        match install(t, &default_build(), &prefix) {
            Ok(dir) => println!("{t}: {}", dir.display()),
            Err(e) => {
                eprintln!("tiger-install: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}
