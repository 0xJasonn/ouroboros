//! A project's settings as forge resolves them, which a run of the project takes.

use std::path::Path;
use std::process::Command;

use ouroboros_evm::{Hardfork, MemSize};

use crate::chimera::Delays;
use crate::runner::Options;

/// The project's `isolate`, `evm_version`, `code_size_limit`, `memory_limit` and invariant
/// delay settings, as forge resolves them from `foundry.toml`, the profile and the
/// environment, into `options`. A forge too old to report `isolate` ran without isolation,
/// one too old to report a delay setting had none, and an unset code size limit is lifted,
/// as forge does in tests; an `evm_version` before Berlin is refused. A memory limit above
/// [`ouroboros_evm::forge_env::MEMORY_LIMIT`] leaves that one, where gas runs out first.
pub fn load(root: &Path, options: &mut Options) -> Result<(), String> {
    let output = Command::new("forge")
        .args(["config", "--json"])
        .current_dir(root)
        .output()
        .map_err(|error| format!("could not run forge: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "forge config failed: {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let config: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("forge config printed no JSON: {error}"))?;
    let isolate = match config.get("isolate") {
        None => false,
        Some(serde_json::Value::Bool(isolate)) => *isolate,
        Some(other) => return Err(format!("forge config's isolate isn't a boolean: {other}")),
    };
    let evm_version = config
        .get("evm_version")
        .and_then(serde_json::Value::as_str)
        .ok_or("forge config reports no evm_version")?;
    let hardfork = Hardfork::from_evm_version(evm_version).ok_or_else(|| {
        format!("evm_version {evm_version} isn't supported: the oldest supported is berlin")
    })?;
    let invariant = config.get("invariant");
    let delay = |name: &str| match invariant.and_then(|invariant| invariant.get(name)) {
        None | Some(serde_json::Value::Null) => Ok(None),
        Some(value) => value
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("forge config's invariant.{name} isn't a count: {value}")),
    };
    let delays = Delays::of_project(delay("max_time_delay")?, delay("max_block_delay")?);
    let code_size_limit = match config.get("code_size_limit") {
        None | Some(serde_json::Value::Null) => usize::MAX,
        Some(value) => value
            .as_u64()
            .and_then(|limit| usize::try_from(limit).ok())
            .ok_or_else(|| format!("forge config's code_size_limit isn't a size: {value}"))?,
    };
    let memory_limit = match config.get("memory_limit") {
        None => ouroboros_evm::forge_env::MEMORY_LIMIT,
        Some(value) => value
            .as_u64()
            .map(|limit| usize::try_from(limit).unwrap_or(usize::MAX))
            .ok_or_else(|| format!("forge config's memory_limit isn't a size: {value}"))?
            .min(ouroboros_evm::forge_env::MEMORY_LIMIT),
    };
    options.config.isolate = isolate;
    options.config.hardfork = hardfork;
    options.config.code_size_limit = code_size_limit;
    options.config.memory_limit = MemSize::new(memory_limit);
    options.delays = delays;
    Ok(())
}
