//! Helpers the integration tests share.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::path::Path;
use std::process::Command;

use ouroboros_forge::artifacts::{self, Index};

/// Builds the fixture `name` into the directory `dir`, which no other test may share, and
/// indexes it.
pub(crate) fn build_fixture(name: &str, dir: &str) -> (std::path::PathBuf, Index) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("fixture_builds")
        .join(dir);
    let (out, cache) = (dir.join("out"), dir.join("cache"));
    let status = Command::new("forge")
        .args([
            "build",
            "--build-info",
            "--extra-output",
            "storageLayout",
            "metadata",
            "--out",
        ])
        .arg(&out)
        .arg("--cache-path")
        .arg(&cache)
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(status.status.success(), "{status:?}");
    let index = Index::new(artifacts::load(&out, &root).unwrap()).with_root(&dir);
    (root, index)
}
