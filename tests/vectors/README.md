# Test vectors

No test vector is stored in this repository. `scripts/download_test_vectors.py`
fetches them at pinned commits into `tests/vectors/downloaded/`, which is ignored
by git, and checks every file against the git blob hash of its source:

```sh
python3 scripts/download_test_vectors.py
```

Files land in `downloaded/<owner>/<repository>/<directory in the repository>/`.

## Sources and attribution

| Source | Commit | Files | License | Used by |
| --- | --- | --- | --- | --- |
| [Soubhik-10/lean-crypto](https://github.com/Soubhik-10/lean-crypto/tree/8096f7bcb49904816219e4b6beefb88fd636f604/crates/lean-sphincs/tests/vectors) | `8096f7bcb49904816219e4b6beefb88fd636f604` | `crates/lean-sphincs/tests/vectors/ethlib.json` | data: CC0-1.0 (EthLib); repository: MIT OR Apache-2.0 | `tests/ethlib_vectors.rs` |
| [nconsigny/SPHINCS-](https://github.com/nconsigny/SPHINCS-/tree/61b63f1aa07c630747db080f65fc5f9e23141d2d/test/fixtures) | `61b63f1aa07c630747db080f65fc5f9e23141d2d` | `test/fixtures/*.json`, `legacy/test/fixtures/*.json` | MIT, Copyright (c) 2026 Nicolas Consigny; EthLib data within: CC0-1.0 | `tests/downloaded_vectors.rs` (ignored by default) |

### lean-crypto `ethlib.json`

26 verification cases of the leanSPHINCS configuration, taken from the
`lean-sphincs` crate of lean-crypto. That crate normalizes to JSON the test data
of [ethereum/EthLib](https://github.com/ethereum/EthLib) at commit
`03547dd83f298a63e6dcceff0a0b75f6142490aa`, `tests/cryptography/sphincs`, and
states the upstream license as CC0-1.0, which is the `LICENSE` of EthLib at that
commit. `expected: null` marks a malformed input length.

### nconsigny/SPHINCS- fixtures

`leansphincs-layered-ethlib.json` vendors the test data of `ethereum/EthLib`
pull request 152 at commit `aa99d5f` (CC0-1.0); the other files are known answers
produced by that repository's own signers, under its MIT license. They follow an
earlier construction (16-byte addresses, no FORS key hash) that this crate does
not implement.

## Redistribution

The files above are not part of this repository and are excluded from the
published crate (`exclude` in `Cargo.toml`), so its `MIT OR Apache-2.0` license
does not apply to them. Anyone who starts to store or ship them must keep the MIT
copyright notice of `nconsigny/SPHINCS-` with its files; the CC0-1.0 data carries
no conditions.
