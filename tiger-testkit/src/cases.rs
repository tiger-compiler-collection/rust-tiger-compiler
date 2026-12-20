// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The cases of `testcases/cases.json`: whole Tiger programs, each with the
//! input that it reads and the output that it must write.

use std::fs;
use std::path::{Path, PathBuf};

/// A case, with the paths of its files.
#[derive(Debug, Clone)]
pub struct Case {
    pub name: String,
    pub source: PathBuf,
    /// The input, if the case has one.
    pub stdin: Option<PathBuf>,
    /// The output that the program must write.
    pub stdout: PathBuf,
}

/// The directory `testcases/` of the workspace.
pub fn root() -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    here.parent().unwrap().join("testcases")
}

/// The cases, in the order of `cases.json`.
pub fn load() -> Vec<Case> {
    let root = root();
    let json = fs::read_to_string(root.join("cases.json")).unwrap();
    // objects of string fields: no field holds a brace, a comma or a colon
    let unquote = |s: &str| s.trim().trim_matches('"').to_owned();
    json.split('{')
        .skip(1)
        .map(|object| {
            let object = &object[..object.find('}').unwrap()];
            let field = |key: &str| {
                object
                    .split(',')
                    .filter_map(|f| f.split_once(':'))
                    .find(|(k, _)| unquote(k) == key)
                    .map(|(_, v)| unquote(v))
            };
            let path = |key: &str| field(key).map(|p| root.join(p));
            Case {
                name: field("name").expect("a name"),
                source: path("source").expect("a source"),
                stdin: path("stdin"),
                stdout: path("stdout").expect("an output"),
            }
        })
        .collect()
}
