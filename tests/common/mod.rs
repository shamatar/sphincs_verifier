#![allow(dead_code)]

pub struct Vector {
    pub name: String,
    pub public_key: Vec<u8>,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
    pub expected: Option<bool>,
}

fn decode_hex(text: &str) -> Vec<u8> {
    let digits = text.strip_prefix("0x").expect("0x prefix").as_bytes();
    let (pairs, remainder) = digits.as_chunks::<2>();
    assert!(remainder.is_empty());
    pairs
        .iter()
        .map(|pair| {
            let pair = core::str::from_utf8(pair).expect("ascii");
            u8::from_str_radix(pair, 16).expect("hex digit")
        })
        .collect()
}

const LEAN_CRYPTO_ETHLIB: &str =
    "Soubhik-10/lean-crypto/crates/lean-sphincs/tests/vectors/ethlib.json";

pub fn ethlib_vectors() -> Vec<Vector> {
    let cases = downloaded_fixture(LEAN_CRYPTO_ETHLIB)
        .expect("fixtures are absent: run scripts/download_test_vectors.py");
    cases
        .as_array()
        .expect("array of cases")
        .iter()
        .map(|case| {
            let field = |name: &str| decode_hex(case[name].as_str().expect("hex string"));
            Vector {
                name: case["name"].as_str().expect("name").to_owned(),
                public_key: field("public_key"),
                message: field("message"),
                signature: field("signature"),
                expected: case["expected"].as_bool(),
            }
        })
        .collect()
}

pub fn ethlib_known_answer() -> Vector {
    ethlib_vectors()
        .into_iter()
        .find(|case| case.name == "verify_valid_known_answer")
        .expect("known answer")
}

/// A verification case of a fixture fetched by `scripts/download_test_vectors.py`.
pub struct DownloadedCase {
    pub name: String,
    pub public_seed: Vec<u8>,
    pub root: Vec<u8>,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
    /// `None` marks malformed input lengths.
    pub expected: Option<bool>,
}

/// `None` when the fixture has not been downloaded.
pub fn downloaded_fixture(path: &str) -> Option<serde_json::Value> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/downloaded");
    let text = std::fs::read_to_string(root.join(path)).ok()?;
    Some(serde_json::from_str(&text).expect("json"))
}

fn hex_field(case: &serde_json::Value, name: &str) -> Vec<u8> {
    decode_hex(case[name].as_str().expect("hex string"))
}

/// EthLib layout: only the `verify` section, with `public_key = root || P`.
pub fn ethlib_verify_cases(fixture: &serde_json::Value) -> Vec<DownloadedCase> {
    fixture["verify"]
        .as_array()
        .expect("verify cases")
        .iter()
        .map(|case| {
            let public_key = hex_field(case, "public_key");
            let (root, public_seed) = public_key.split_at(public_key.len() / 2);
            DownloadedCase {
                name: case["name"].as_str().expect("name").to_owned(),
                public_seed: public_seed.to_vec(),
                root: root.to_vec(),
                message: hex_field(case, "message"),
                signature: hex_field(case, "signature"),
                expected: case["output"].as_bool(),
            }
        })
        .collect()
}

/// Known answer layout: valid signatures under `pkSeed` and `pkRoot`,
/// each an `node_bytes` value padded with zeros to 32 bytes.
pub fn known_answer_cases(fixture: &serde_json::Value, node_bytes: usize) -> Vec<DownloadedCase> {
    let key_word = |case: &serde_json::Value, name: &str| {
        let word = hex_field(case, name);
        let (value, padding) = word.split_at(node_bytes);
        assert!(padding.iter().all(|byte| *byte == 0));
        value.to_vec()
    };
    fixture["vectors"]
        .as_array()
        .expect("vectors")
        .iter()
        .map(|case| DownloadedCase {
            name: case["label"].as_str().expect("label").to_owned(),
            public_seed: key_word(case, "pkSeed"),
            root: key_word(case, "pkRoot"),
            message: hex_field(case, "message"),
            signature: hex_field(case, "sig"),
            expected: Some(true),
        })
        .collect()
}
