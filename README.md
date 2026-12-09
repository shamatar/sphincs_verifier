# sphincs_verifier

A `no_std` verifier for leanSPHINCS: SPHINCS+ style hash-based signatures over
Keccak-256, as specified for Ethereum in [EthLib](https://github.com/ethereum/EthLib).
Verification only; there is no key generation and no signing.

Crate uses somewhat misuse-defensive programming style, but standard technique of newtypes
and marker types to avoid accidential hash pollution or Address type misuse. Even though it is
not important for corrent implementation, it doesn't affect performance and adds readability.

Crate is friendly for external Keccak implementation override (zkVMs, hardware) via single
trait implementation.

> **Status: draft.** The code has not been audited. Only one parameter set is
> checked against reference test vectors, see [Parameter sets](#parameter-sets).

## Usage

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

The message is always 32 bytes. The public key is `seed || root`.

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
| `LeanSphincsEthLib` | 16 | 8, 8, 10 | 24 × 10 | 64 / 4 / 128 | 7740 | 32 |
| `Lean128Hypertree` | 16 | 6, 6, 22 | 16 × 9 | 32 / 16 / 300 | 4668 | 32 |
| `Lean128SingleTree` | 16 | 27 | 18 × 11 | 43 / 8 / 180 | 4596 | 32 |
| `Lean144Hypertree` | 18 | 6, 6, 22 | 18 × 9 | 36 / 16 / 340 | 5826 | 36 |
| `Lean144SingleTree` | 18 | 27 | 18 × 11 | 48 / 8 / 205 | 5260 | 36 |
| `Lean160Hypertree` | 20 | 6, 6, 22 | 18 × 9 | 40 / 16 / 376 | 6712 | 40 |
| `Lean160SingleTree` | 20 | 27 | 17 × 11 | 54 / 8 / 232 | 5724 | 40 |

- `LeanSphincsEthLib` follows EthLib at commit
  `03547dd83f298a63e6dcceff0a0b75f6142490aa` and passes its verification vectors.
- The six `Lean*` sets take their sizes from the designs compared at
  [sphincs.art](https://sphincs.art/comparison-5b6d8dcabec9b700/). Their hash
  conventions are **assumed** to equal the EthLib ones and are not checked against
  any reference, so do not rely on them for interoperability yet.

Further sets over the same hash conventions are declared with the
`keccak_parameter_set!` macro, which checks the signature size at compile time.

## Construction

- `Th(P, ADRS, M) = Keccak256(P || ADRS || M)` truncated to the node size, with a
  32-byte address in the FIPS 205 layout.
- `H_msg = Keccak256(R || PK.seed || PK.root || message || counter)`, one block per
  big-endian 32-bit counter value.
- WOTS+C: no checksum chains; a 4-byte counter in the signature makes the digits of
  the codeword sum up to a fixed target.
- Signature: `R || FORS (secret || path per tree) || per layer: counter || chain values || path`.

## Design

Every part is a trait, so that a parameter set is a type and a mismatch between
parts is a compile error:

- `TweakableHash`: `Th`, split by the shape of the hashed message.
- `Fors`, `WotsPlusC`, `Hypertree`: sizes and digit / position accessors.
- `MessageDigest`: `H_msg` and the split of its output into FORS and tree indexes.
- `SphincsParameters`: ties the above together.
- `KeccakImplementation`, `KeccakReusableHasher`, `KeccakTranscript`: the hash
  backend. A hasher that absorbed input has a different type until it is finalized.
- `Address<State>`: fields can only be set in order, and only a complete address
  can be hashed.
- `SignatureReader`: the signature is consumed field by field.

Parameter constraints are checked at compile time.

## Features and `no_std`

The crate is `no_std` and does not allocate.

- `sha3` (default): `keccak::sha3_backend::Sha3Keccak`, a backend over the `sha3` crate.

Without it, implement `KeccakImplementation` for your own backend.

Minimum supported Rust version: 1.88.

## Testing

Test vectors are not stored in the repository. Download them first:

```sh
python3 scripts/download_test_vectors.py
```

```sh
cargo test
```

`tests/vectors/README.md` lists the sources, pinned commits and licenses.
The fixtures of `nconsigny/SPHINCS-` follow an earlier construction that this
crate does not implement; their test is ignored by default.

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
