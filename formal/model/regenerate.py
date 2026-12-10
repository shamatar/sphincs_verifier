#!/usr/bin/env python3
"""Regenerate from the working Rust source, or compare it with the checked-in model."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODEL = Path(__file__).resolve().parent
ROOT = MODEL.parent.parent
CHARON = os.environ.get("CHARON", "charon")
AENEAS = os.environ.get("AENEAS", "aeneas")
CHARON_REV = "3f69bd9f4c823f77943875ae377a43b7e2c3117a"
AENEAS_REV = "0a8562f"
RUSTFLAGS = ["--crate-type", "lib", "--edition", "2024", "--crate-name", "sphincs_verifier", "src/lib.rs"]
OPTIONS = ["--sysroot", "default", "--preset=aeneas"]


def check_version(tool, flag, revision):
    version = subprocess.check_output([tool, flag], text=True, stderr=subprocess.STDOUT).strip()
    if revision not in version:
        raise SystemExit(f"Expected {tool} at {revision}, got {version}")


def translate(ir, directory, namespace, *options):
    subprocess.run([AENEAS, "-backend", "lean", "-abort-on-error", "-no-progress-bar",
                    "-namespace", namespace, "-dest", directory, *options, ir], check=True)


def extract_verifier(work):
    # Specialize the three generic dispatch functions at the concrete Ethereum
    # parameter set. The staged changes are compiler attributes and the entry
    # point, so the recovery bodies come directly from the working tree.
    staged = work / "crate"
    shutil.copytree(ROOT / "src", staged / "src")
    lib = staged / "src/lib.rs"
    entry = (MODEL / "extract/verify_ethereum.rs").read_text()
    lib.write_text("#![feature(rustc_attrs)]\n" + lib.read_text() + "\n" + entry)
    for filename, declaration in [("verifier.rs", "pub fn verify<"),
                                   ("verifier.rs", "pub fn verify_slice<"),
                                   ("hypertree.rs", "pub(crate) fn recover_root<")]:
        path = staged / "src" / filename
        code = path.read_text()
        if code.count(declaration) != 1:
            raise SystemExit(f"Cannot identify {declaration} in {filename}")
        path.write_text(code.replace(declaration, "#[rustc_force_inline]\n" + declaration))

    ir = work / "verifier.llbc"
    subprocess.run([CHARON, "rustc", *OPTIONS, "--include", "core::option",
                    "--opaque", "core::option::Option::ok_or",
                    "--start-from", "crate::verify_ethereum", "--mir", "optimized",
                    "--rustc-arg=-Zmir-enable-passes=+ForceInline,-Inline", "--dest-file", ir,
                    "--", *RUSTFLAGS, "-Cdebug-assertions=yes", "-Coverflow-checks=yes"],
                   cwd=staged, check=True)
    translate(ir, work, "SphincsRust", "-eval-drops", "-filter-trait-methods", "-loops-to-rec",
              "-split-files", "-subdir", "Generated/Verifier")

    # The emitter writes an explicit lambda for the trait's implicit const
    # argument. Supply the binder and its identity argument to Lean explicitly.
    path = work / "Generated/Verifier/Funs.lean"
    text = path.read_text()
    function = "sig_reader.BasicSignatureReader.Insts.Sphincs_verifierSig_readerSignatureReader.read_into"
    original = f"read_into := fun (N : Std.Usize) =>\n    {function}\n"
    fixed = f"read_into := fun {{N : Std.Usize}} =>\n    {function} (N := N)\n"
    if text.count(original) != 1:
        raise SystemExit("Unexpected Aeneas reader instance")
    path.write_text(text.replace(original, fixed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update generated Lean files")
    parser.add_argument("--whole", action="store_true",
                        help="regenerate and check only the Ethereum verifier call graph")
    args = parser.parse_args()
    check_version(CHARON, "version", CHARON_REV)
    check_version(AENEAS, "-version", AENEAS_REV)
    with tempfile.TemporaryDirectory(prefix="sphincs-model-") as temporary:
        work = Path(temporary)
        extract_verifier(work)
        files = [(work / "Generated/Verifier" / name, MODEL / "Generated/Verifier" / name)
                 for name in ("Types.lean", "Funs.lean")]
        if not args.whole:
            ir = work / "parameters.llbc"
            subprocess.run([CHARON, "cargo", *OPTIONS, "--consts", "values", "--dest-file", ir,
                            "--", "--locked", "--offline", "--lib"], cwd=MODEL / "extract", check=True,
                           env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")})
            translate(ir, work, "RustParams")
            files.append((work / "Parameters.lean", MODEL / "Generated/Parameters.lean"))
        for source, target in files:
            if re.search(r"\b(?:sorry|admit|axiom)\b", source.read_text()):
                raise SystemExit(f"Incomplete translation in {source.name}")
            if args.write:
                shutil.copyfile(source, target)
            elif source.read_bytes() != target.read_bytes():
                raise SystemExit(f"Stale model: {target}")
    print("Checked the Rust extractions." if not args.write else "Updated the Rust extractions.")


if __name__ == "__main__":
    main()
