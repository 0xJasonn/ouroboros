//! The fork source against a local JSON-RPC server that serves a made-up chain, and one live
//! check against a public endpoint (ignored by default: it needs the network).

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

use alloy_primitives::{Address, B256, U256, address};
use ouroboros_fork::{FetchError, Fork, Remote};
use serde_json::{Value, json};

const TOKEN: Address = address!("00000000000000000000000000000000000000aa");
const BLOCK: u64 = 1234;

/// What the fake chain answers for one call.
fn answer(method: &str, params: &[Value]) -> Value {
    let block = |at: &Value| {
        assert_eq!(
            at,
            &json!(format!("{BLOCK:#x}")),
            "{method} at the pinned block"
        );
    };
    match method {
        "eth_chainId" => json!("0x1"),
        "eth_getBlockByNumber" => {
            assert!(params[0] == json!("latest") || params[0] == json!(format!("{BLOCK:#x}")));
            json!({"number": format!("{BLOCK:#x}"), "timestamp": "0x6000", "miner": TOKEN.to_string(),
                   "mixHash": B256::repeat_byte(7).to_string(), "gasLimit": "0x1c9c380", "baseFeePerGas": "0x7"})
        }
        "eth_getCode" => {
            block(&params[1]);
            json!(if params[0] == json!(TOKEN.to_string()) {
                "0x6001600055"
            } else {
                "0x"
            })
        }
        "eth_getBalance" => {
            block(&params[1]);
            json!(if params[0] == json!(TOKEN.to_string()) {
                "0x64"
            } else {
                "0x0"
            })
        }
        "eth_getTransactionCount" => {
            block(&params[1]);
            json!("0x1")
        }
        "eth_getStorageAt" => {
            block(&params[2]);
            // Slot k holds k + 1.
            let key =
                U256::from_str_radix(params[1].as_str().unwrap().trim_start_matches("0x"), 16)
                    .unwrap();
            json!(format!("{:#066x}", key + U256::from(1)))
        }
        "eth_getAccountInfo" => {
            let at = [params[0].clone(), params[1].clone()];
            json!({"code": answer("eth_getCode", &at), "balance": answer("eth_getBalance", &at),
                   "nonce": answer("eth_getTransactionCount", &at)})
        }
        "eth_getStorageValues" => {
            block(&params[1]);
            let (address, keys) = params[0].as_object().unwrap().iter().next().unwrap();
            assert!(keys.as_array().unwrap().len() <= 1024, "reth's cap");
            let values: Vec<Value> = keys
                .as_array()
                .unwrap()
                .iter()
                .map(|key| {
                    answer(
                        "eth_getStorageAt",
                        &[json!(address), key.clone(), params[1].clone()],
                    )
                })
                .collect();
            // reth answers with lowercase addresses.
            json!({address.to_ascii_lowercase(): values})
        }
        other => panic!("unexpected method {other}"),
    }
}

struct Server {
    url: String,
    /// HTTP requests served.
    requests: Arc<AtomicUsize>,
    /// Calls served, in order, each its method, a space and its first param.
    calls: Arc<Mutex<Vec<String>>>,
}

/// Serves `reply` for every HTTP request: given the batch, the JSON to send back.
fn serve(reply: fn(&[Value]) -> (u16, String)) -> Server {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let requests = Arc::new(AtomicUsize::new(0));
    let calls = Arc::new(Mutex::new(Vec::new()));
    let (served, seen) = (Arc::clone(&requests), Arc::clone(&calls));
    thread::spawn(move || {
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut length = 0;
            loop {
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                if line == "\r\n" || line.is_empty() {
                    break;
                }
                if let Some(value) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    length = value.trim().parse().unwrap();
                }
            }
            let mut body = vec![0; length];
            reader.read_exact(&mut body).unwrap();
            let batch: Vec<Value> = serde_json::from_slice(&body).unwrap();
            seen.lock().unwrap().extend(batch.iter().map(|call| {
                format!(
                    "{} {}",
                    call["method"].as_str().unwrap(),
                    call["params"].get(0).unwrap_or(&Value::Null)
                )
            }));
            served.fetch_add(1, Ordering::SeqCst);
            let (status, text) = reply(&batch);
            let response = format!(
                "HTTP/1.1 {status} X\r\ncontent-type: application/json\r\ncontent-length: {}\r\nconnection: close\r\n\r\n{text}",
                text.len()
            );
            stream.write_all(response.as_bytes()).unwrap();
        }
    });
    Server {
        url,
        requests,
        calls,
    }
}

/// The fake chain, answering each batch in reverse order, as an endpoint may.
fn chain(batch: &[Value]) -> (u16, String) {
    let replies: Vec<Value> = batch
        .iter()
        .rev()
        .map(|call| {
            let params = call["params"].as_array().unwrap();
            json!({"jsonrpc": "2.0", "id": call["id"], "result": answer(call["method"].as_str().unwrap(), params)})
        })
        .collect();
    (200, Value::Array(replies).to_string())
}

/// The fake chain on an endpoint without `eth_getStorageValues` and `eth_getAccountInfo`.
fn legacy(batch: &[Value]) -> (u16, String) {
    if batch.iter().any(|call| {
        call["method"] == "eth_getStorageValues" || call["method"] == "eth_getAccountInfo"
    }) {
        let replies: Vec<Value> = batch
            .iter()
            .map(|call| json!({"id": call["id"], "error": {"code": -32601, "message": "the method eth_getStorageValues does not exist/is not available"}}))
            .collect();
        return (200, Value::Array(replies).to_string());
    }
    chain(batch)
}

fn scratch(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("ouroboros-fork-test-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

#[test]
fn latest_is_pinned_and_gives_the_block_environment() {
    let server = serve(chain);
    let fork = Fork::open(&server.url, None, None).unwrap();
    let block = fork.block();
    assert_eq!((block.chain_id, block.number), (1, BLOCK));
    assert_eq!(block.timestamp, U256::from(0x6000));
    assert_eq!(block.coinbase, TOKEN);
    assert_eq!(block.prevrandao, B256::repeat_byte(7));
    assert_eq!(block.base_fee, U256::from(7));
    assert_eq!(block.gas_limit, U256::from(30_000_000));
    // Later fetches ask at the pinned number, not at "latest" (checked in `answer`).
    fork.account(TOKEN).unwrap();
}

#[test]
fn an_account_is_one_request_and_then_known() {
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    let account = fork.account(TOKEN).unwrap();
    assert_eq!(account.code.as_ref(), &[0x60, 0x01, 0x60, 0x00, 0x55]);
    assert_eq!((account.balance, account.nonce), (U256::from(100), 1));
    assert_eq!(server.requests.load(Ordering::SeqCst), 2);
    assert_eq!(fork.account(TOKEN).unwrap(), account);
    assert_eq!(server.requests.load(Ordering::SeqCst), 2);
    assert_eq!(fork.requests(), 2);
}

#[test]
fn slots_not_yet_known_are_one_batch_without_repeats() {
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    assert_eq!(fork.slot(TOKEN, U256::from(5)).unwrap(), U256::from(6));
    let keys: Vec<U256> = [9, 5, 9, 1].into_iter().map(U256::from).collect();
    let values = fork.slots(TOKEN, &keys).unwrap();
    assert_eq!(values, [10, 6, 10, 2].map(U256::from));
    assert_eq!(server.requests.load(Ordering::SeqCst), 3);
    let storage_calls = server
        .calls
        .lock()
        .unwrap()
        .iter()
        .filter(|c| c.starts_with("eth_getStorageValues"))
        .count();
    assert_eq!(storage_calls, 2, "slot 5, then 1 and 9");
    let last = server.calls.lock().unwrap().last().cloned().unwrap();
    assert_eq!(
        last.matches("0x").count(),
        3,
        "the address and two keys: {last}"
    );
}

#[test]
fn more_slots_than_a_batch_go_in_several_requests() {
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    let keys: Vec<U256> = (0..2500u64).map(U256::from).collect();
    let values = fork.slots(TOKEN, &keys).unwrap();
    assert!(
        values
            .iter()
            .zip(&keys)
            .all(|(v, k)| *v == k + U256::from(1))
    );
    // 1024, 1024 and 452 slots.
    assert_eq!(server.requests.load(Ordering::SeqCst), 1 + 3);
    assert_eq!(fork.requests(), 4);
}

#[test]
fn a_second_run_reads_the_cache_and_asks_nothing() {
    let dir = scratch("cache");
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), Some(&dir)).unwrap();
    let account = fork.account(TOKEN).unwrap();
    fork.slots(TOKEN, &[U256::from(3), U256::MAX - U256::from(1)])
        .unwrap();
    fork.save().unwrap();
    assert!(dir.join("1").join(format!("{BLOCK}.json")).exists());

    let again = Fork::open(&server.url, Some(BLOCK), Some(&dir)).unwrap();
    let before = server.requests.load(Ordering::SeqCst);
    assert_eq!(again.account(TOKEN).unwrap(), account);
    assert_eq!(again.slot(TOKEN, U256::from(3)).unwrap(), U256::from(4));
    assert_eq!(
        again.slot(TOKEN, U256::MAX - U256::from(1)).unwrap(),
        U256::MAX
    );
    assert_eq!(server.requests.load(Ordering::SeqCst), before);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_run_that_fetched_nothing_new_leaves_the_cache_file_alone() {
    let dir = scratch("unchanged");
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), Some(&dir)).unwrap();
    fork.account(TOKEN).unwrap();
    fork.save().unwrap();
    let file = dir.join("1").join(format!("{BLOCK}.json"));
    let again = Fork::open(&server.url, Some(BLOCK), Some(&dir)).unwrap();
    again.account(TOKEN).unwrap();
    std::fs::remove_file(&file).unwrap();
    again.save().unwrap();
    assert!(!file.exists(), "saved with nothing new");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_cache_file_for_another_header_is_refused() {
    let dir = scratch("other");
    let server = serve(chain);
    let file = dir.join("1").join(format!("{BLOCK}.json"));
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    let other = json!({"number": BLOCK, "header": {"timestamp": "0x1", "miner": "x", "mix_hash": "y"},
                       "accounts": {}, "slots": {}});
    std::fs::write(&file, other.to_string()).unwrap();
    assert!(
        matches!(Fork::open(&server.url, Some(BLOCK), Some(&dir)), Err(FetchError::Cache(m)) if m.contains("another block"))
    );
    std::fs::write(&file, "{not json").unwrap();
    assert!(matches!(
        Fork::open(&server.url, Some(BLOCK), Some(&dir)),
        Err(FetchError::Cache(_))
    ));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_batch_over_the_burst_is_split_and_the_smaller_size_kept() {
    let server = serve(|batch| {
        if batch.len() > 12 {
            let text = r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32005,"message":"request costs 200 rate-limit units, more than the limit's burst of 120"}}"#;
            return (429, text.into());
        }
        legacy(batch)
    });
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    let keys: Vec<U256> = (0..60u64).map(U256::from).collect();
    let values = fork.slots(TOKEN, &keys).unwrap();
    assert!(
        values
            .iter()
            .zip(&keys)
            .all(|(v, k)| *v == k + U256::from(1))
    );
    // eth_getStorageValues refused, then 50 refused, 25 refused, then 12 at a time: 5
    // batches for 60 slots.
    assert_eq!(server.requests.load(Ordering::SeqCst), 1 + 1 + 2 + 5);
    let more: Vec<U256> = (100..112u64).map(U256::from).collect();
    fork.slots(TOKEN, &more).unwrap();
    assert_eq!(
        server.requests.load(Ordering::SeqCst),
        1 + 1 + 2 + 5 + 1,
        "the smaller size is kept, and eth_getStorageValues isn't asked again"
    );
}

#[test]
fn a_rate_limited_request_waits_and_is_sent_again() {
    static REFUSED: AtomicUsize = AtomicUsize::new(0);
    let server = serve(|batch| {
        if REFUSED.fetch_add(1, Ordering::SeqCst) < 4 {
            return (
                429,
                r#"{"error":{"code":-32005,"message":"rate limited, try again in 2ms"}}"#.into(),
            );
        }
        chain(batch)
    });
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    assert_eq!(fork.block().number, BLOCK);
    assert_eq!(server.requests.load(Ordering::SeqCst), 5);
}

#[test]
fn a_whole_batch_refused_with_status_200_is_split() {
    let server = serve(|batch| {
        if batch.len() > 1 {
            return (200, r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32600,"message":"batch size limit"}}"#.into());
        }
        chain(batch)
    });
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    assert_eq!(fork.account(TOKEN).unwrap().balance, U256::from(100));
}

#[test]
fn an_account_without_eth_get_account_info_takes_three_calls_once_asked() {
    let server = serve(legacy);
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    assert_eq!(fork.account(TOKEN).unwrap().balance, U256::from(100));
    fork.account(address!("00000000000000000000000000000000000000bb"))
        .unwrap();
    let calls = server.calls.lock().unwrap().clone();
    let asked = |method: &str| calls.iter().filter(|c| c.starts_with(method)).count();
    assert_eq!(asked("eth_getAccountInfo "), 1, "{calls:?}");
    assert_eq!(asked("eth_getCode "), 2);
}

#[test]
fn an_account_is_one_call_with_eth_get_account_info() {
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    fork.account(TOKEN).unwrap();
    let calls = server.calls.lock().unwrap().clone();
    assert_eq!(calls.len(), 3, "chain id, block, account info: {calls:?}");
}

#[test]
fn an_empty_account_is_empty() {
    let server = serve(chain);
    let fork = Fork::open(&server.url, Some(BLOCK), None).unwrap();
    let other = fork
        .account(address!("00000000000000000000000000000000000000bb"))
        .unwrap();
    assert_eq!(
        other,
        Remote {
            nonce: 1,
            ..Remote::default()
        }
    );
}

#[test]
fn an_http_error_is_retried_then_reported() {
    let server = serve(|_| (503, "busy".into()));
    let error = Fork::open(&server.url, Some(BLOCK), None).err().unwrap();
    assert!(
        matches!(&error, FetchError::Transport(m) if m.contains("503") && m.contains("busy")),
        "{error}"
    );
    assert_eq!(server.requests.load(Ordering::SeqCst), 3);
}

#[test]
fn an_rpc_error_is_reported() {
    let server = serve(|batch| {
        let replies: Vec<Value> = batch
            .iter()
            .map(|call| json!({"id": call["id"], "error": {"code": -32000, "message": "header not found"}}))
            .collect();
        (200, Value::Array(replies).to_string())
    });
    assert!(
        matches!(Fork::open(&server.url, Some(BLOCK), None), Err(FetchError::Rpc(m)) if m.contains("header not found"))
    );
}

#[test]
fn a_missing_block_is_reported() {
    let server = serve(|batch| {
        let replies: Vec<Value> = batch
            .iter()
            .map(|call| {
                let result = if call["method"] == "eth_chainId" {
                    json!("0x1")
                } else {
                    Value::Null
                };
                json!({"id": call["id"], "result": result})
            })
            .collect();
        (200, Value::Array(replies).to_string())
    });
    assert!(
        matches!(Fork::open(&server.url, Some(BLOCK), None), Err(FetchError::Rpc(m)) if m.contains("no such block"))
    );
}

#[test]
fn an_unreachable_endpoint_is_a_transport_error() {
    let port = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let result = Fork::open(&format!("http://127.0.0.1:{port}"), Some(BLOCK), None);
    assert!(matches!(result, Err(FetchError::Transport(_))));
}

#[test]
fn an_offline_fork_serves_what_it_holds_and_fails_the_rest() {
    let block = ouroboros_fork::BlockEnv {
        chain_id: 1,
        number: BLOCK,
        timestamp: U256::ZERO,
        coinbase: Address::ZERO,
        prevrandao: B256::ZERO,
        gas_limit: U256::ZERO,
        base_fee: U256::ZERO,
    };
    let account = Remote {
        nonce: 3,
        ..Remote::default()
    };
    let fork = Fork::offline(
        block,
        [(TOKEN, account.clone())],
        [((TOKEN, U256::from(1)), U256::from(2))],
    );
    assert_eq!(fork.account(TOKEN).unwrap(), account);
    assert_eq!(fork.slot(TOKEN, U256::from(1)).unwrap(), U256::from(2));
    assert!(matches!(
        fork.slot(TOKEN, U256::from(2)),
        Err(FetchError::Transport(_))
    ));
    assert!(matches!(
        fork.account(Address::ZERO),
        Err(FetchError::Transport(_))
    ));
    assert_eq!(fork.requests(), 0);
}

/// Truebit's purchase contract at the block of hevm's tutorial: its code size (read with
/// `cast` on 2026-11-12) and 150 of its slots in one read.
#[test]
#[ignore = "needs the network"]
fn live_truebit_at_24190506() {
    let url = std::env::var("FORK_URL").unwrap_or_else(|_| "https://ethereum.reth.rs/rpc".into());
    let fork = Fork::open(&url, Some(24_190_506), None).unwrap();
    assert_eq!(fork.block().chain_id, 1);
    let purchase = fork
        .account(address!("764C64b2A09b09Acb100B80d8c505Aa6a0302EF2"))
        .unwrap();
    assert_eq!(purchase.code.len(), 2240);
    let keys: Vec<U256> = (0..150u64).map(U256::from).collect();
    assert_eq!(
        fork.slots(address!("764C64b2A09b09Acb100B80d8c505Aa6a0302EF2"), &keys)
            .unwrap()
            .len(),
        150
    );
}
