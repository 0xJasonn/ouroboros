//! Loading `out/`: every contract artifact, sorted by identifier, whichever threads parse
//! them.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::path::{Path, PathBuf};

use ouroboros_forge::artifacts::{self, Error};

/// A fresh, empty directory for one test.
/// `out/` in a fresh, empty project directory for one test.
fn scratch(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("ouroboros-artifacts-{name}-{}", std::process::id()));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
    let out = dir.join("out");
    std::fs::create_dir_all(&out).unwrap();
    out
}

fn load(out: &Path) -> Result<Vec<artifacts::Artifact>, Error> {
    let loaded = artifacts::load(out, out.parent().unwrap());
    std::fs::remove_dir_all(out.parent().unwrap()).unwrap();
    loaded
}

/// The text of `source`, defining contract `name`.
fn text(name: &str) -> String {
    format!("contract {name} {{ string constant NAME = \"{name}\"; }}\n")
}

/// Writes forge's artifact for contract `name` in `source` to `out/<file>/<name>.json`, with
/// the hash of [`text`] as its source's, and that text to `source` under `out`'s parent.
fn write_artifact(out: &Path, source: &str, name: &str) {
    let text = text(name);
    let path = out.parent().unwrap().join(source);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, &text).unwrap();
    write_json(out, source, name, &text);
}

/// Writes only the artifact, compiled from `text`.
fn write_json(out: &Path, source: &str, name: &str, text: &str) {
    let file = source.rsplit('/').next().unwrap();
    let dir = out.join(file);
    std::fs::create_dir_all(&dir).unwrap();
    let hash = alloy_primitives::keccak256(text.as_bytes());
    let json = format!(
        r#"{{"abi":[],"bytecode":{{"object":"0x6001"}},"storageLayout":{{"storage":[],"types":null}},"metadata":{{"settings":{{"compilationTarget":{{"{source}":"{name}"}}}},"sources":{{"{source}":{{"keccak256":"{hash}"}}}}}}}}"#
    );
    std::fs::write(dir.join(format!("{name}.json")), json).unwrap();
}

#[test]
fn every_artifact_is_loaded_sorted_by_identifier() {
    let out = scratch("many");
    let mut expected = Vec::new();
    // More files than cores, in nested directories, so several threads share them.
    for i in 0..64 {
        let source = format!("test/T{i}.t.sol");
        let name = format!("C{i}");
        write_artifact(&out, &source, &name);
        expected.push(format!("{source}:{name}"));
    }
    std::fs::create_dir_all(out.join("build-info")).unwrap();
    std::fs::write(out.join("build-info/0.json"), "not an artifact").unwrap();
    std::fs::write(
        out.join("T0.t.sol/NoMetadata.json"),
        r#"{"abi":[],"bytecode":{"object":"0x"}}"#,
    )
    .unwrap();
    std::fs::write(out.join("T0.t.sol/notes.txt"), "not json").unwrap();
    expected.sort();

    let loaded = load(&out);

    let ids: Vec<String> = loaded
        .unwrap()
        .iter()
        .map(artifacts::Artifact::id)
        .collect();
    assert_eq!(ids, expected);
}

#[test]
fn an_empty_out_directory_loads_nothing() {
    let out = scratch("empty");
    let loaded = load(&out);
    assert!(loaded.unwrap().is_empty());
}

#[test]
fn the_first_malformed_file_by_path_is_reported() {
    let out = scratch("malformed");
    for i in 0..16 {
        write_artifact(&out, &format!("src/S{i}.sol"), &format!("C{i}"));
    }
    std::fs::create_dir_all(out.join("A.sol")).unwrap();
    std::fs::write(out.join("A.sol/Bad.json"), "{").unwrap();
    std::fs::create_dir_all(out.join("Z.sol")).unwrap();
    std::fs::write(out.join("Z.sol/Bad.json"), "{").unwrap();

    let loaded = load(&out);

    match loaded {
        Err(Error::Json { path, .. }) => assert!(path.ends_with("A.sol/Bad.json"), "{path:?}"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_source_read_from_disk_gives_its_literals() {
    let out = scratch("literals");
    write_artifact(&out, "src/A.sol", "A");
    let loaded = load(&out).unwrap();
    assert_eq!(loaded[0].literals, vec![b"A".to_vec()]);
}

#[test]
fn a_source_changed_since_the_build_is_an_error() {
    let out = scratch("changed");
    write_artifact(&out, "src/A.sol", "A");
    std::fs::write(out.parent().unwrap().join("src/A.sol"), text("B")).unwrap();
    match load(&out) {
        Err(Error::Changed { path }) => assert_eq!(path, "src/A.sol"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn an_artifact_without_a_storage_layout_is_an_error() {
    // An artifact without a layout, by a compiler at `version` if one is given.
    let without = |version: Option<&str>| {
        let out = scratch("no-layout");
        write_artifact(&out, "src/A.sol", "A");
        let json = out.join("A.sol/A.json");
        let written = std::fs::read_to_string(&json).unwrap();
        let mut stripped = written.replace(r#""storageLayout":{"storage":[],"types":null},"#, "");
        assert_ne!(stripped, written);
        if let Some(version) = version {
            let with = stripped.replace(
                r#""metadata":{"settings""#,
                &format!(r#""metadata":{{"compiler":{{"version":"{version}"}},"settings""#),
            );
            assert_ne!(with, stripped);
            stripped = with;
        }
        std::fs::write(&json, stripped).unwrap();
        load(&out)
    };
    match without(None) {
        Err(Error::NoLayout { path }) => assert!(path.ends_with("A.sol/A.json"), "{path:?}"),
        other => panic!("{other:?}"),
    }
    assert!(matches!(
        without(Some("0.5.13+commit.5b0b510c")),
        Err(Error::NoLayout { .. })
    ));
    // A compiler that writes no layout, as solc did before 0.5.13, is let through.
    let old = without(Some("0.4.26+commit.4563c3fc")).unwrap();
    assert_eq!(old.len(), 1);
    assert_eq!(old[0].layout, Default::default());
}

#[test]
fn a_rewritten_source_is_read_from_the_full_build_info() {
    let out = scratch("rewritten");
    let compiled = text("Rewritten");
    write_json(&out, "test/A.t.sol", "A", &compiled);
    let path = out.parent().unwrap().join("test/A.t.sol");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, text("A")).unwrap();
    std::fs::create_dir_all(out.join("build-info")).unwrap();
    let info = serde_json::json!({
        "id": "0",
        "input": {"sources": {"test/A.t.sol": {"content": compiled}}},
        "output": {"contracts": {}},
    });
    std::fs::write(out.join("build-info/0.json"), info.to_string()).unwrap();
    let loaded = load(&out).unwrap();
    assert_eq!(loaded[0].literals, vec![b"Rewritten".to_vec()]);
}

/// A library's file the compiler named by an include path (`src/B.sol`), which isn't at that
/// path under the root, is read from the full build info, which lists it by its path on disk.
#[test]
fn a_source_named_by_an_include_path_is_read_from_the_build_info_by_its_hash() {
    let out = scratch("include-path");
    let compiled = text("B");
    write_json(&out, "src/B.sol", "B", &compiled);
    std::fs::create_dir_all(out.join("build-info")).unwrap();
    let info = serde_json::json!({
        "id": "0",
        "input": {"sources": {"lib/dep/src/B.sol": {"content": compiled}}},
        "output": {"contracts": {}},
    });
    std::fs::write(out.join("build-info/0.json"), info.to_string()).unwrap();
    let loaded = load(&out).unwrap();
    assert_eq!(loaded[0].literals, vec![b"B".to_vec()]);
}

/// Writes forge's build cache under `out`'s parent, listing `artifacts` (paths under `out`) as
/// the only ones the last build wrote, in forge 1.10's shape: by contract, compiler version
/// and profile.
fn write_cache(out: &Path, artifacts: &[&str]) {
    let files: serde_json::Map<String, serde_json::Value> = artifacts
        .iter()
        .enumerate()
        .map(|(i, path)| {
            let artifact = serde_json::json!({"path": path, "build_id": "0"});
            let entry = serde_json::json!({
                "artifacts": {format!("C{i}"): {"0.8.38": {"default": artifact}}},
            });
            (format!("src/{i}.sol"), entry)
        })
        .collect();
    let cache = serde_json::json!({"_format": "", "files": files, "builds": ["0"]});
    let dir = out.parent().unwrap().join("cache");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("solidity-files-cache.json"), cache.to_string()).unwrap();
}

/// `forge test` with dynamic test linking writes a `VmContractHelper…` artifact, without a
/// storage layout, beside the test's own. ouroboros's build then rewrites the test's
/// artifact but leaves that one, which forge's cache no longer lists.
#[test]
fn an_artifact_the_last_build_didnt_write_is_skipped() {
    let out = scratch("stale");
    write_artifact(&out, "test/A.t.sol", "A");
    std::fs::write(
        out.join("A.t.sol/VmContractHelper0.json"),
        r#"{"abi":[],"bytecode":{"object":"0x"},"metadata":{"settings":{"compilationTarget":{"test/A.t.sol":"VmContractHelper0"}},"sources":{}}}"#,
    )
    .unwrap();
    write_cache(&out, &["A.t.sol/A.json"]);
    let loaded = load(&out).unwrap();
    let names: Vec<&str> = loaded
        .iter()
        .map(|artifact| artifact.name.as_str())
        .collect();
    assert_eq!(names, ["A"]);
}

#[test]
fn a_malformed_build_cache_is_an_error() {
    let out = scratch("bad-cache");
    write_artifact(&out, "src/A.sol", "A");
    let dir = out.parent().unwrap().join("cache");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("solidity-files-cache.json"), "not json").unwrap();
    match load(&out) {
        Err(Error::Json { path, .. }) => {
            assert!(
                path.ends_with("cache/solidity-files-cache.json"),
                "{path:?}"
            );
        }
        other => panic!("{other:?}"),
    }
}
