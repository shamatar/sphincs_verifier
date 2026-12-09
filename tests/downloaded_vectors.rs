//! Verification cases of the fixtures fetched by `scripts/download_test_vectors.py`.
//! Skipped when the fixtures are absent.

#![cfg(feature = "sha3")]

mod common;

use common::DownloadedCase;
use sphincs_verifier::keccak::KeccakImplementation;
use sphincs_verifier::keccak::sha3_backend::Sha3Keccak;
use sphincs_verifier::message_digest::Message;
use sphincs_verifier::params::LeanSphincsEthLib;
use sphincs_verifier::tweakable_hash::KeccakTweakableHash;
use sphincs_verifier::{
    PublicKey, SphincsParameters, keccak_parameter_set, signature_bytes, verify_slice,
};

keccak_parameter_set! {
    struct LeanSphincsKeccak {
        node_bytes: 16,
        layer_heights: [26],
        fors_trees: 24,
        fors_height: 10,
        wots_chains: 64,
        wots_chain_length: 4,
        wots_target_sum: 120,
        signature_bytes: 5684,
    }
}

keccak_parameter_set! {
    struct LeanSphincsF {
        node_bytes: 16,
        layer_heights: [26],
        fors_trees: 20,
        fors_height: 9,
        wots_chains: 64,
        wots_chain_length: 4,
        wots_target_sum: 122,
        signature_bytes: 4660,
    }
}

keccak_parameter_set! {
    struct LeanSphincsS {
        node_bytes: 16,
        layer_heights: [26],
        fors_trees: 13,
        fors_height: 12,
        wots_chains: 64,
        wots_chain_length: 4,
        wots_target_sum: 128,
        signature_bytes: 4164,
    }
}

keccak_parameter_set! {
    struct LeanSphincs23 {
        node_bytes: 16,
        layer_heights: [25],
        fors_trees: 13,
        fors_height: 12,
        wots_chains: 64,
        wots_chain_length: 4,
        wots_target_sum: 128,
        signature_bytes: 4148,
    }
}

/// `None` for malformed input lengths, otherwise whether the signature is accepted.
fn verdict<const N: usize, P>(case: &DownloadedCase) -> Option<bool>
where
    P: SphincsParameters<Hash = KeccakTweakableHash<N>, Message = Message>,
{
    let seed = <[u8; N]>::try_from(case.public_seed.as_slice()).ok()?;
    let root = <[u8; N]>::try_from(case.root.as_slice()).ok()?;
    let message = Message::try_from(case.message.as_slice()).ok()?;
    if case.signature.len() != signature_bytes::<P>() {
        return None;
    }

    let public_key = PublicKey::<P::Hash> {
        seed: seed.into(),
        root: root.into(),
    };
    let result = verify_slice::<P, _, _>(
        &public_key,
        &message,
        &case.signature,
        &mut Sha3Keccak::new_hasher(),
        &mut Sha3Keccak::new_transcript(),
    );
    Some(result.is_ok())
}

/// Returns the cases whose verdict differs from the fixture.
fn run<const N: usize, P>(path: &str, cases: Vec<DownloadedCase>) -> Vec<String>
where
    P: SphincsParameters<Hash = KeccakTweakableHash<N>, Message = Message>,
{
    let total = cases.len();
    let mut disagreements = Vec::new();
    for case in cases {
        let actual = verdict::<N, P>(&case);
        if actual != case.expected {
            disagreements.push(format!(
                "{path}: {}: expected {:?}, got {actual:?}",
                case.name, case.expected
            ));
        }
    }
    println!(
        "{path}: {total} cases, {} agree, {} disagree",
        total - disagreements.len(),
        disagreements.len()
    );
    disagreements
}

#[test]
#[ignore = "fixtures follow EthLib aa99d5f and the upstream `keccak` branch: \
            16-byte addresses and no FORS key hash, which this crate does not implement"]
fn downloaded_verification_vectors() {
    const ETHLIB: &str = "nconsigny/SPHINCS-/test/fixtures/leansphincs-layered-ethlib.json";
    let Some(ethlib) = common::downloaded_fixture(ETHLIB) else {
        println!("fixtures are absent: run scripts/download_test_vectors.py");
        return;
    };
    let known_answers = |path: &str| {
        let fixture = common::downloaded_fixture(path).expect("fixture");
        common::known_answer_cases(&fixture, 16)
    };

    let mut disagreements =
        run::<16, LeanSphincsEthLib>(ETHLIB, common::ethlib_verify_cases(&ethlib));

    const LAYERED: &str = "nconsigny/SPHINCS-/test/fixtures/leansphincs-layered-keccak-kat.json";
    disagreements.extend(run::<16, LeanSphincsEthLib>(
        LAYERED,
        known_answers(LAYERED),
    ));

    const REGULAR: &str = "nconsigny/SPHINCS-/test/fixtures/leansphincs-keccak-kat.json";
    disagreements.extend(run::<16, LeanSphincsKeccak>(
        REGULAR,
        known_answers(REGULAR),
    ));

    const F: &str = "nconsigny/SPHINCS-/test/fixtures/leansphincs-f-keccak-kat.json";
    disagreements.extend(run::<16, LeanSphincsF>(F, known_answers(F)));

    const S: &str = "nconsigny/SPHINCS-/test/fixtures/leansphincs-s-keccak-kat.json";
    disagreements.extend(run::<16, LeanSphincsS>(S, known_answers(S)));

    const LEGACY_23: &str = "nconsigny/SPHINCS-/legacy/test/fixtures/leansphincs23-keccak-kat.json";
    disagreements.extend(run::<16, LeanSphincs23>(
        LEGACY_23,
        known_answers(LEGACY_23),
    ));

    assert!(disagreements.is_empty(), "{}", disagreements.join("\n"));
}
