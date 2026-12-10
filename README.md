# sphincs_verifier

A `no_std` verifier for leanSPHINCS: SPHINCS+ style hash-based signatures over
Keccak-256, as specified for Ethereum in
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) and, earlier, in
[EthLib](https://github.com/ethereum/EthLib).
Verification only; there is no key generation and no signing.

Crate uses somewhat misuse-defensive programming style, but standard technique of newtypes
and marker types to avoid accidential hash pollution or Address type misuse. Even though it is
not important for corrent implementation, it doesn't affect performance and adds readability.

Crate is friendly for external Keccak implementation override (zkVMs, hardware) via single
trait implementation.

> **Status: draft.** The code has not been audited, and the upstream scheme is itself
> under audit and may change. Only two parameter sets are checked against reference
> test vectors, see [Parameter sets](#parameter-sets).

## Usage

The current leanSPHINCS, with a 36-byte public key and a 36-byte message:

```rust
use sphincs_verifier::keccak::sha3_backend::Sha3Keccak;
use sphincs_verifier::params::LeanSphincs;
use sphincs_verifier::{
    PublicKey, SphincsParameters, VerificationError, verify_slice_with_keccak,
};

type Key = PublicKey<<LeanSphincs as SphincsParameters>::Hash>;

fn check(
    public_key: &[u8; 36],
    message: &[u8; 36],
    signature: &[u8],
) -> Result<(), VerificationError> {
    let public_key = Key::from_slice(public_key).expect("seed || root");
    verify_slice_with_keccak::<LeanSphincs, Sha3Keccak>(&public_key, message, signature)
}
```

The earlier EthLib configuration, with a 32-byte public key and a 32-byte message:

```rust
use sphincs_verifier::keccak::sha3_backend::Sha3Keccak;
use sphincs_verifier::params::LeanSphincsEthLib;
use sphincs_verifier::{VerificationError, verify_slice_with_packed_key};

fn check(
    public_key: &[u8; 32],
    message: &[u8; 32],
    signature: &[u8],
) -> Result<(), VerificationError> {
    verify_slice_with_packed_key::<LeanSphincsEthLib, Sha3Keccak>(public_key, message, signature)
}
```

The message type belongs to the parameter set (`SphincsParameters::Message`):
36 bytes for `LeanSphincs`, 32 bytes for `LeanSphincsEthLib`. The public key is `seed || root`.

| Function | Public key | Signature | Keccak state |
| --- | --- | --- | --- |
| `verify` | `PublicKey` | `SignatureReader` | passed by the caller |
| `verify_slice` | `PublicKey` | `&[u8]`, length checked first | passed by the caller |
| `verify_with_keccak` | `PublicKey` | `SignatureReader` | created per call |
| `verify_slice_with_keccak` | `PublicKey` | `&[u8]`, length checked first | created per call |
| `verify_with_packed_key` | `&[u8; 32]` | `SignatureReader` | created per call |
| `verify_slice_with_packed_key` | `&[u8; 32]` | `&[u8]`, length checked first | created per call |

The `packed_key` functions exist for parameter sets with 16-byte nodes only.
The first two functions let the caller keep the Keccak state outside of the call,
which matters where creating it is expensive.

## Parameter sets

All sets live in `sphincs_verifier::params`.

| Set | Node bytes | Layer heights, bottom first | FORS trees × height | WOTS+C chains / length / target sum | Signature bytes | Public key bytes |
| --- | ---: | --- | --- | --- | ---: | ---: |
| `LeanSphincs` | 18 | 5, 5, 18 | 16 × 10 | 36 / 16 / 340 | 5646 | 36 |
| `LeanSphincsEthLib` | 16 | 8, 8, 10 | 24 × 10 | 64 / 4 / 128 | 7740 | 32 |

- `LeanSphincs` follows `ethereum/lean-sphincs` at commit
  `b57b139f5e52a7ee0cdefe1283176fd9b898ced9` and passes the signature vectors of its
  EVM and Lean test suites.
- `LeanSphincsEthLib` follows EthLib at commit
  `03547dd83f298a63e6dcceff0a0b75f6142490aa` and passes its verification vectors.
  EthLib has since removed leanSPHINCS.

Further sets are declared with the `keccak_parameter_set!` macro (EthLib conventions)
or the `keccak_parameter_set_with_context!` macro (`ethereum/lean-sphincs`
conventions); both check the signature size at compile time.

## Construction

- `Th(P, ADRS, M) = Keccak256(P || ADRS || M)` truncated to the node size.
- WOTS+C, FORS, the trees, the address fields and the signature layout are shared
  by all sets. Two things differ:

| | `LeanSphincs` | The other sets |
| --- | --- | --- |
| `ADRS` | 22 bytes, FIPS 205 compressed address | 32 bytes, FIPS 205 address |
| `H_msg` | `Keccak256(R \|\| PK.seed \|\| PK.root \|\| 0x00 \|\| len(context) \|\| context \|\| message)`, one block | `Keccak256(R \|\| PK.seed \|\| PK.root \|\| message \|\| counter)`, one block per big-endian 32-bit counter value |

- The context of `LeanSphincs` is `leanSPHINCS:n18:h5.5.18:k16a10w16v36T340`.
- WOTS+C: no checksum chains; a 4-byte counter in the signature makes the digits of
  the codeword sum up to a fixed target.
- Signature: `R || FORS (secret || path per tree) || per layer: counter || chain values || path`.

## Design

Every part is a trait, so that a parameter set is a type and a mismatch between
parts is a compile error:

- `TweakableHash`: `Th`, split by the shape of the hashed message.
- `Fors`, `WotsPlusC`, `Hypertree`: sizes and digit / position accessors.
- `MessageDigest`: `H_msg` and the split of its output into FORS and tree indexes.
- `SphincsParameters`: ties the above together. The hash, the address layout, the
  message type and the message digest are its associated types, and each of them
  has to agree with the others for a set to compile.
- `KeccakImplementation`, `KeccakReusableHasher`, `KeccakTranscript`: the hash
  backend. A hasher that absorbed input has a different type until it is finalized.
- `Address<State, Layout>`: fields can only be set in order, and only a complete
  address can be hashed. The `AddressLayout` (`FullAddress` or `CompressedAddress`)
  is an associated type of the parameter set and of its hash, so an address is
  built directly in the bytes that get hashed. Addresses are built by the crate
  only, and `AddressLayout` is sealed; a layout is checked at compile time to
  hold every value put into it.
- `SignatureReader`: the signature is consumed field by field.

Parameter constraints are checked at compile time. Conditions that follow from
them are `debug_assert!`s; the only assertion kept in release builds is on a hash
sequence that was left open.

## Features and `no_std`

The crate is `no_std` and does not allocate.

- `sha3` (default): `keccak::sha3_backend::Sha3Keccak`, a backend over the `sha3` crate.

Without it, implement `KeccakImplementation` for your own backend.

Minimum supported Rust version: 1.88.

## Formal verification

Lean checks the Aeneas extraction of the Ethereum-profile slice verifier against Ethereum’s executable leanSPHINCS specification. The proof covers acceptance, rejection and termination under the streaming Keccak contract. Run `lake build` from `formal/proof`. [Equivalence theorem](formal/review/Equivalence.lean) · [Review scope](formal/review/README.md) · [Build and regeneration instructions](formal/proof/README.md)

## Testing

Test vectors are not stored in the repository. Download them first:

```sh
python3 scripts/download_test_vectors.py
```

```sh
cargo test
```

`tests/miri.rs` holds one accepted and one rejected signature per parameter set,
few enough to run under [Miri](https://github.com/rust-lang/miri):

```sh
MIRIFLAGS=-Zmiri-disable-isolation RUSTFLAGS='--cfg keccak_backend="soft"' cargo +nightly miri test --test miri
```

Isolation is disabled for the vectors to be read from disk, and the portable Keccak
backend is selected because Miri does not interpret the ARMv8 SHA-3 instructions.

`tests/vectors/README.md` lists the sources, pinned commits and licenses.
The vectors of `ethereum/lean-sphincs` are embedded in its Solidity and Lean test
sources and are parsed from there. The fixtures of `nconsigny/SPHINCS-` follow an
earlier construction that this crate does not implement; their test is ignored by
default.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.

This covers the content of this repository. The test vectors are downloaded from
third parties, are not part of it, and stay under their own terms, see
[tests/vectors/README.md](tests/vectors/README.md).

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.
