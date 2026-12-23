// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Parse each `.tig` file in `testcases/` of the repository.

mod common;
use common::parse;
use std::fs;
use std::path::{Path, PathBuf};

fn tiger_sources(dir: &Path) -> Vec<PathBuf> {
    let mut sources = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            sources.extend(tiger_sources(&path));
        } else if path.extension().is_some_and(|ext| ext == "tig") {
            sources.push(path);
        }
    }
    sources.sort();
    sources
}

#[test]
fn every_test_program_parses() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testcases");
    let sources = tiger_sources(&root);
    assert!(!sources.is_empty(), "no .tig files in {}", root.display());

    let failures: Vec<String> = sources
        .iter()
        .filter_map(|path| {
            let input = fs::read_to_string(path).unwrap();
            let error = parse(&input).err()?;
            let name = path.strip_prefix(&root).unwrap().display();
            Some(format!("{name}: {error:?}"))
        })
        .collect();
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}
