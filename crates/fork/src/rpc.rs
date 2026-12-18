//! JSON-RPC over HTTP: one request carries a batch of calls. Public endpoints limit how much a
//! request may ask and how fast: a batch over the limit is split and the smaller size kept, a
//! request told to wait waits, and other failures are sent again a fixed number of times.
//! Waiting changes when an answer comes, never what it is.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Duration;

use serde_json::{Value, json};

use crate::FetchError;

/// Calls in the first batch; halved while the endpoint says a request asks too much.
const FIRST_BATCH: usize = 50;
/// Tries per HTTP request for failures other than limits.
const TRIES: usize = 3;
/// Waits per HTTP request before a rate limit counts as a failure.
const WAITS: u32 = 20;
/// The longest one HTTP request may take, reply included.
const TIMEOUT: Duration = Duration::from_secs(60);

pub(crate) struct Client {
    agent: ureq::Agent,
    url: String,
    batch: AtomicUsize,
    requests: AtomicUsize,
}

/// Why one HTTP request got no batch reply.
enum Failure {
    /// The request asks more than the endpoint ever allows: send fewer calls.
    TooBig(FetchError),
    /// Over the rate for now: send it again after this long.
    Wait(Option<Duration>, FetchError),
    Other(FetchError),
}

impl Client {
    pub(crate) fn new(url: &str) -> Self {
        let config = ureq::Agent::config_builder()
            .timeout_global(Some(TIMEOUT))
            .http_status_as_error(false)
            .build();
        Self {
            agent: config.into(),
            url: url.to_owned(),
            batch: AtomicUsize::new(FIRST_BATCH),
            requests: AtomicUsize::new(0),
        }
    }

    /// HTTP requests sent so far, failed ones included.
    pub(crate) fn requests(&self) -> usize {
        self.requests.load(Ordering::Relaxed)
    }

    /// The results of `calls` (method, params), in their order.
    pub(crate) fn batch(&self, calls: &[(&str, Value)]) -> Result<Vec<Value>, FetchError> {
        let mut results = Vec::with_capacity(calls.len());
        let mut rest = calls;
        while !rest.is_empty() {
            let (chunk, _) = rest.split_at(rest.len().min(self.batch.load(Ordering::Relaxed)));
            let sent = self.send(chunk)?;
            rest = rest.get(sent.len()..).unwrap_or_default();
            results.extend(sent);
        }
        Ok(results)
    }

    /// The results of one batch, `calls`, or of its first part when the endpoint makes the
    /// batch smaller: the caller sends the rest.
    fn send(&self, calls: &[(&str, Value)]) -> Result<Vec<Value>, FetchError> {
        let mut calls = calls;
        let (mut tries, mut waits) = (0, 0);
        loop {
            let body: Vec<Value> = calls
                .iter()
                .enumerate()
                .map(|(id, (method, params))| json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}))
                .collect();
            let failure = match self.post(&Value::Array(body).to_string()) {
                Ok(reply) => match match_replies(calls.len(), reply) {
                    Ok(results) => return Ok(results),
                    // A call's error is the endpoint's answer; asking again gives it again.
                    Err(e @ (FetchError::Rpc(_) | FetchError::Unsupported(_))) => return Err(e),
                    Err(e) => Failure::Other(e),
                },
                Err(failure) => failure,
            };
            match failure {
                Failure::TooBig(e) => {
                    if calls.len() == 1 {
                        return Err(e);
                    }
                    let smaller = calls.len() / 2;
                    self.batch.store(smaller, Ordering::Relaxed);
                    calls = calls.split_at(smaller).0;
                }
                Failure::Wait(after, e) => {
                    if waits == WAITS {
                        return Err(e);
                    }
                    thread::sleep(
                        after.unwrap_or_else(|| Duration::from_millis(250 << waits.min(4))),
                    );
                    waits += 1;
                }
                Failure::Other(e) => {
                    tries += 1;
                    if tries == TRIES {
                        return Err(e);
                    }
                }
            }
        }
    }

    fn post(&self, body: &str) -> Result<Value, Failure> {
        self.requests.fetch_add(1, Ordering::Relaxed);
        let other = |e: String| Failure::Other(FetchError::Transport(e));
        let mut response = self
            .agent
            .post(&self.url)
            .header("content-type", "application/json")
            .send(body)
            .map_err(|e| other(e.to_string()))?;
        let status = response.status();
        let text = response
            .body_mut()
            .with_config()
            .limit(1 << 30)
            .read_to_string()
            .map_err(|e| other(e.to_string()))?;
        if status.as_u16() == 429 || status.as_u16() == 413 {
            return Err(limit(
                &text,
                FetchError::Transport(format!("HTTP {status}: {}", head(&text))),
            ));
        }
        if !status.is_success() {
            return Err(other(format!("HTTP {status}: {}", head(&text))));
        }
        let reply: Value = serde_json::from_str(&text)
            .map_err(|e| Failure::Other(FetchError::Malformed(format!("{e}: {}", head(&text)))))?;
        // Some endpoints refuse a whole batch with one error object and status 200.
        if let Some(error) = reply.get("error") {
            return Err(limit(&text, FetchError::Rpc(error.to_string())));
        }
        Ok(reply)
    }
}

/// What a refusal says to do: a request over a size or burst limit is split, one over the rate
/// waits (as long as the endpoint says, when it says), anything else is an ordinary failure.
fn limit(text: &str, error: FetchError) -> Failure {
    let lower = text.to_ascii_lowercase();
    if [
        "burst",
        "too large",
        "batch size",
        "batch limit",
        "too many calls",
        "exceeds",
    ]
    .iter()
    .any(|word| lower.contains(word))
    {
        return Failure::TooBig(error);
    }
    if ["rate", "too many requests", "try again"]
        .iter()
        .any(|word| lower.contains(word))
    {
        return Failure::Wait(retry_after(&lower), error);
    }
    Failure::Other(error)
}

/// The wait in a message like "try again in 938ms" (or "in 2s").
fn retry_after(text: &str) -> Option<Duration> {
    let (_, rest) = text.split_once("try again in ")?;
    let unit = rest.trim_start_matches(|c: char| c.is_ascii_digit());
    let n: u64 = rest.strip_suffix(unit)?.parse().ok()?;
    if unit.starts_with("ms") {
        Some(Duration::from_millis(n))
    } else if unit.starts_with('s') {
        Some(Duration::from_secs(n))
    } else {
        None
    }
}

/// The results of a batch reply, ordered by id: an endpoint may answer in any order.
fn match_replies(count: usize, reply: Value) -> Result<Vec<Value>, FetchError> {
    let Value::Array(replies) = reply else {
        return Err(FetchError::Malformed(format!(
            "a batch reply that is not an array: {}",
            head(&reply.to_string())
        )));
    };
    let mut results = vec![None; count];
    for mut reply in replies {
        let Some(id) = reply.get("id").and_then(Value::as_u64) else {
            return Err(FetchError::Malformed(format!(
                "a reply without an id: {}",
                head(&reply.to_string())
            )));
        };
        let Some(slot) = usize::try_from(id).ok().and_then(|id| results.get_mut(id)) else {
            return Err(FetchError::Malformed(format!(
                "a reply to id {id}, which was not asked"
            )));
        };
        if let Some(error) = reply.get("error") {
            return Err(rpc_error(error));
        }
        let Some(result) = reply.get_mut("result") else {
            return Err(FetchError::Malformed(format!(
                "a reply without a result: {}",
                head(&reply.to_string())
            )));
        };
        *slot = Some(result.take());
    }
    results
        .into_iter()
        .enumerate()
        .map(|(id, result)| {
            result.ok_or_else(|| FetchError::Malformed(format!("no reply to id {id}")))
        })
        .collect()
}

/// A call's error reply; a method the endpoint lacks is told apart, so the caller can use
/// another one.
fn rpc_error(error: &Value) -> FetchError {
    let text = error.to_string();
    let lower = text.to_ascii_lowercase();
    let missing = [
        "method not found",
        "not supported",
        "does not exist",
        "not available",
    ];
    if error.get("code").and_then(Value::as_i64) == Some(-32601)
        || missing.iter().any(|m| lower.contains(m))
    {
        return FetchError::Unsupported(text);
    }
    FetchError::Rpc(text)
}

/// The start of `text`, for an error message.
fn head(text: &str) -> &str {
    let end = text.char_indices().nth(200).map_or(text.len(), |(i, _)| i);
    text.split_at(end).0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replies_are_ordered_by_id() {
        let reply = json!([{"id": 1, "result": "b"}, {"id": 0, "result": "a"}]);
        assert_eq!(
            match_replies(2, reply).unwrap(),
            vec![json!("a"), json!("b")]
        );
    }

    #[test]
    fn a_missing_method_is_unsupported() {
        let reply = json!([{"id": 0, "error": {"code": -32601, "message": "the method eth_getStorageValues does not exist/is not available"}}]);
        assert!(matches!(
            match_replies(1, reply),
            Err(FetchError::Unsupported(_))
        ));
        let reply = json!([{"id": 0, "error": {"code": -32000, "message": "Method not found"}}]);
        assert!(matches!(
            match_replies(1, reply),
            Err(FetchError::Unsupported(_))
        ));
    }

    #[test]
    fn a_missing_reply_is_malformed() {
        let reply = json!([{"id": 0, "result": "a"}]);
        assert!(matches!(
            match_replies(2, reply),
            Err(FetchError::Malformed(_))
        ));
    }

    #[test]
    fn an_unasked_id_is_malformed() {
        let reply = json!([{"id": 5, "result": "a"}]);
        assert!(matches!(
            match_replies(1, reply),
            Err(FetchError::Malformed(_))
        ));
    }

    #[test]
    fn an_error_reply_is_an_rpc_error() {
        let reply = json!([{"id": 0, "error": {"code": -32000, "message": "missing trie node"}}]);
        assert!(
            matches!(match_replies(1, reply), Err(FetchError::Rpc(m)) if m.contains("missing trie node"))
        );
    }

    #[test]
    fn a_reply_that_is_not_an_array_is_malformed() {
        let reply = json!({"id": 0, "error": {"code": -32600, "message": "batch too large"}});
        assert!(matches!(
            match_replies(1, reply),
            Err(FetchError::Malformed(_))
        ));
    }

    #[test]
    fn a_reply_without_a_result_is_malformed() {
        assert!(matches!(
            match_replies(1, json!([{"id": 0}])),
            Err(FetchError::Malformed(_))
        ));
    }

    #[test]
    fn a_burst_refusal_splits_and_a_rate_refusal_waits() {
        let burst = r#"{"error":{"code":-32005,"message":"request costs 200 rate-limit units, more than the limit's burst of 120"}}"#;
        assert!(matches!(limit(burst, malformed()), Failure::TooBig(_)));
        let rate = r#"{"error":{"code":-32005,"message":"rate limited, try again in 938ms"}}"#;
        assert!(
            matches!(limit(rate, malformed()), Failure::Wait(Some(d), _) if d == Duration::from_millis(938))
        );
        assert!(matches!(
            limit("Too Many Requests", malformed()),
            Failure::Wait(None, _)
        ));
        assert!(matches!(
            limit("internal error", malformed()),
            Failure::Other(_)
        ));
    }

    #[test]
    fn retry_after_reads_milliseconds_and_seconds() {
        assert_eq!(retry_after("try again in 2s"), Some(Duration::from_secs(2)));
        assert_eq!(
            retry_after("try again in 15ms please"),
            Some(Duration::from_millis(15))
        );
        assert_eq!(retry_after("try again in a while"), None);
        assert_eq!(retry_after("slow down"), None);
    }

    fn malformed() -> FetchError {
        FetchError::Malformed(String::new())
    }

    #[test]
    fn head_cuts_at_a_character_boundary() {
        let text = "é".repeat(300);
        assert_eq!(head(&text).chars().count(), 200);
        assert_eq!(head("short"), "short");
    }
}
