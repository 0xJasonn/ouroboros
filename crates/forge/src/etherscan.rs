//! The verified ABI of a deployed contract, from Etherscan's v2 multichain API, for the
//! `--target <addr>` run path and, on a fork, the contracts a test names as targets that no
//! artifact matches: with it the engine makes typed per-selector calldata, as it
//! does from a project's artifacts. The key comes from `ETHERSCAN_API_KEY` (the env or a
//! `.env`), never logged; the chain id is the fork's. A contract whose source Etherscan
//! doesn't have is an error here; recovering an ABI from the bytecode is the caller's
//! fallback.

use std::time::Duration;

use alloy_json_abi::JsonAbi;
use serde::Deserialize;

/// The v2 endpoint: one key covers every chain, selected by `chainid`.
const ENDPOINT: &str = "https://api.etherscan.io/v2/api";
/// The longest the one request may take.
const TIMEOUT: Duration = Duration::from_secs(30);

/// Etherscan's envelope: `result` is the ABI as a JSON string when `status` is "1", else a
/// message ("Contract source code not verified", a rate-limit notice, ...).
#[derive(Deserialize)]
struct Response {
    status: String,
    message: String,
    result: String,
}

/// The verified ABI of `address` on the chain `chainid`, fetched with `key`.
pub fn abi(chainid: u64, address: alloy_primitives::Address, key: &str) -> Result<JsonAbi, String> {
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .timeout_global(Some(TIMEOUT))
        .build()
        .into();
    let address = address.to_string();
    let body = agent
        .get(ENDPOINT)
        .query_pairs([
            ("chainid", chainid.to_string().as_str()),
            ("module", "contract"),
            ("action", "getabi"),
            ("address", address.as_str()),
            ("apikey", key),
        ])
        .call()
        .map_err(|error| format!("Etherscan request failed: {error}"))?
        .body_mut()
        .read_to_string()
        .map_err(|error| format!("Etherscan reply couldn't be read: {error}"))?;
    parse(&body)
}

/// The ABI in Etherscan's envelope `body`, or why there is none. The key never appears here,
/// so an error is safe to show.
fn parse(body: &str) -> Result<JsonAbi, String> {
    let response: Response = serde_json::from_str(body)
        .map_err(|error| format!("Etherscan reply wasn't the expected JSON: {error}"))?;
    if response.status != "1" {
        // On status 0 the detail is in `result` ("Contract source code not verified", a
        // rate-limit notice); `message` is only "NOTOK".
        return Err(format!(
            "Etherscan returned no ABI ({}): {}",
            response.message, response.result
        ));
    }
    serde_json::from_str(&response.result)
        .map_err(|error| format!("Etherscan's ABI didn't parse: {error}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_verified_abi_parses_into_its_functions() {
        let body = r#"{"status":"1","message":"OK","result":"[{\"type\":\"function\",\"name\":\"rescue\",\"inputs\":[],\"outputs\":[],\"stateMutability\":\"nonpayable\"},{\"type\":\"function\",\"name\":\"setWallet\",\"inputs\":[{\"name\":\"next\",\"type\":\"address\"}],\"outputs\":[],\"stateMutability\":\"nonpayable\"}]"}"#;
        let abi = parse(body).unwrap();
        let mut names: Vec<&str> = abi
            .functions()
            .map(|function| function.name.as_str())
            .collect();
        names.sort_unstable();
        assert_eq!(names, ["rescue", "setWallet"]);
    }

    #[test]
    fn an_unverified_contract_is_an_error_with_its_message() {
        let body =
            r#"{"status":"0","message":"NOTOK","result":"Contract source code not verified"}"#;
        let error = parse(body).unwrap_err();
        assert!(
            error.contains("Contract source code not verified"),
            "{error}"
        );
    }

    #[test]
    fn a_rate_limit_notice_is_an_error_not_an_abi() {
        let body = r#"{"status":"0","message":"NOTOK","result":"Max rate limit reached"}"#;
        let error = parse(body).unwrap_err();
        assert!(error.contains("Max rate limit reached"), "{error}");
    }

    #[test]
    fn a_reply_that_isnt_the_envelope_is_an_error() {
        let error = parse("<html>gateway timeout</html>").unwrap_err();
        assert!(error.contains("expected JSON"), "{error}");
    }
}
