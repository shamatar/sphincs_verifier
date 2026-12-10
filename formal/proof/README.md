# Checking the verification

Run `lake build` from this directory. Lake pins the Aeneas runtime and the Ethereum specification, both on Lean 4.36.0. The default targets check the component proofs, the review statement and the allowed axioms. They also execute the Rust extraction and Ethereum specification against the eight verification cases in the pinned Ethereum test suite. A first build needs network access to fetch the packages. The mathlib build cache can be fetched with `lake exe cache get`.

Regenerate and compare the Rust model from the repository root with this command.

```sh
python3 formal/model/regenerate.py
```

Use the `aeneas` and `charon` executables from [the pinned release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.10-0a8562f), or set `AENEAS` and `CHARON` to their paths. Charon uses Rust nightly-2026-11-25. Pass `--write` to update the checked-in generated files.

## Proof coverage

| Rust code | Machine-checked claim |
| --- | --- |
| `bits::read_bits_be` | Every in-bounds field of up to 64 bits with a representable end offset terminates and returns its most-significant-bit-first value. The value equals the corresponding quotient and remainder of Ethereum’s big-endian integer. |
| Final root comparison | For any two candidate and expected root buffers of the same size, the mismatch flag is true exactly when their byte lists differ. |
| WOTS+C digit extraction | For every 32-byte codeword and every one of the 36 chains, the four-bit Rust read equals the digit formula used by Ethereum’s `Spec.digits`. |
| Message digest | The Keccak input bytes, 28-bit hypertree index, and all 16 ten-bit FORS indices match the interpreted result of Ethereum’s `Spec.digest` for every randomizer, key, and message. |
| Hypertree position | All three Rust tree/leaf pairs agree with Ethereum for every 64-bit starting index. |
| WOTS+C digit sum | The Rust range loop computes Ethereum’s sum over all 36 digits, including the Rust bounds and overflow checks. |
| Compressed addresses | Every field write preserves the surrounding bytes, and all verifier address constructors serialize to Ethereum’s `Spec.adrs`. |
| Hash operations | Single-node, ordered-pair, codeword and streaming sequence hashing use the expected input bytes, output length and reset behavior under the Keccak contract. |
| Merkle paths | The extracted path recovery consumes exactly 18 bytes per sibling and computes Ethereum’s ordered climb for the supplied parent addresses. |
| WOTS+C recovery | For any 652-byte WOTS+C signature, the 36 chain walks, target-sum rejection and resulting public key agree with Ethereum’s `Spec.wotsPkFromSig`. |
| FORS recovery | For any 3,168-byte FORS signature and 16 valid indices, the Rust verifier consumes exactly those bytes and returns Ethereum’s `Spec.forsPkFromSig`. |
| Hypertree recovery | The three Rust layers, with heights 5, 5 and 18, propagate the same rejection or produce the same final root as Ethereum’s three `Spec.verifyLayer` calls. |
| `BasicSignatureReader::read_into` | A complete field consumes exactly the specified prefix. A short field returns `None` and preserves the cursor and destination. |
| `LeanSphincs` | Signature size, node and message widths, FORS and WOTS+C parameters, layer count and heights, and the exact context bytes agree with Ethereum. |
| `LeanSphincsEthLib` | The Rust signature size is 7,740 bytes. The Ethereum equivalence statement is scoped to `LeanSphincs`. |
| `verify_slice::<LeanSphincs, _, _>` | For every signature of length other than 5,646 the full entry point agrees with Ethereum, before hashing. The Rust result distinguishes too short and too long, and preserves both caller-supplied hash states. |

## Full verifier model

The default regeneration command also extracts the specialized application of `verify_slice::<LeanSphincs, _, _>` with mutable hash and transcript arguments. Pass `--whole` to compare just that extraction. The [entry point](../model/extract/verify_ethereum.rs) and [model](../model/Verifier.lean) connect this call to the Ethereum parameter set and to a streaming Keccak contract. Extraction retains the FORS, WOTS+C and Merkle recovery bodies.

The generic extraction originally lost Rust's equality between associated types. Keeping the layer loop in a helper parameterized by the WOTS hash removes a borrow-join failure after specialization. The extraction script applies inlining attributes in a temporary copy of the source, enables overflow checks and debug assertions, and compares the resulting Lean to the checked-in files.

## End-to-end theorem

The main theorem covers every typed public key and message and every representable signature slice under the fresh-state Keccak contract. Its two cases cover malformed lengths and complete recovery through the final root comparison. The default build rejects unexpected axioms in this theorem and its dependencies. [Theorem and statement](../review/Equivalence.lean) · [Human review scope](../review/README.md)
