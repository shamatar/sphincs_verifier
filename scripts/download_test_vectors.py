#!/usr/bin/env python3
"""Downloads the test fixtures from their source repositories at pinned commits.

Files land in tests/vectors/downloaded/<owner>/<repository>/<directory in the repository>/,
which is ignored by git. Only the standard library is used.

When the GITHUB_TOKEN environment variable is set, it authenticates the directory
listings (api.github.com only), which are otherwise rate limited per address.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import sys
import urllib.request
from typing import NamedTuple, Optional, Tuple


class Source(NamedTuple):
    repository: str
    commit: str
    directory: str
    # Every JSON file of the directory when `None`.
    files: Optional[Tuple[str, ...]]


LEAN_SPHINCS_COMMIT = "b57b139f5e52a7ee0cdefe1283176fd9b898ced9"

SOURCES = (
    Source(
        repository="ethereum/lean-sphincs",
        commit=LEAN_SPHINCS_COMMIT,
        directory="evm/test",
        files=("LeanSphincs.t.sol",),
    ),
    Source(
        repository="ethereum/lean-sphincs",
        commit=LEAN_SPHINCS_COMMIT,
        directory="formal/Tests",
        files=("Spec.lean",),
    ),
    Source(
        repository="Soubhik-10/lean-crypto",
        commit="8096f7bcb49904816219e4b6beefb88fd636f604",
        directory="crates/lean-sphincs/tests/vectors",
        files=("ethlib.json",),
    ),
    Source(
        repository="nconsigny/SPHINCS-",
        commit="61b63f1aa07c630747db080f65fc5f9e23141d2d",
        directory="test/fixtures",
        files=None,
    ),
    Source(
        repository="nconsigny/SPHINCS-",
        commit="61b63f1aa07c630747db080f65fc5f9e23141d2d",
        directory="legacy/test/fixtures",
        files=None,
    ),
)

OUTPUT_ROOT = pathlib.Path(__file__).resolve().parent.parent / "tests" / "vectors" / "downloaded"
GITHUB_API = "https://api.github.com/"
MAX_FILE_BYTES = 16 * 1024 * 1024
TIMEOUT_SECONDS = 60


def fetch(url: str) -> bytes:
    headers = {"User-Agent": "test-vector-downloader"}
    token = os.environ.get("GITHUB_TOKEN")
    if token and url.startswith(GITHUB_API):
        headers["Authorization"] = f"Bearer {token}"
    request = urllib.request.Request(url, headers=headers)
    body = bytearray()
    with urllib.request.urlopen(request, timeout=TIMEOUT_SECONDS) as response:
        # A single sized read may return early, so read until the end of the stream.
        while True:
            chunk = response.read(64 * 1024)
            if not chunk:
                break
            body += chunk
            if len(body) > MAX_FILE_BYTES:
                raise RuntimeError(f"{url}: larger than {MAX_FILE_BYTES} bytes")
    return bytes(body)


def git_blob_sha1(content: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(content) + content).hexdigest()


def list_fixtures(source: Source) -> list[dict]:
    listing = json.loads(
        fetch(
            f"{GITHUB_API}repos/{source.repository}"
            f"/contents/{source.directory}?ref={source.commit}"
        )
    )
    fixtures = []
    for entry in listing:
        name = entry["name"]
        if entry["type"] != "file":
            continue
        if source.files is None and not name.endswith(".json"):
            continue
        if source.files is not None and name not in source.files:
            continue
        if "/" in name or "\\" in name or name.startswith("."):
            raise RuntimeError(f"{source.directory}: unexpected file name {name!r}")
        fixtures.append({"name": name, "sha": entry["sha"]})

    if source.files is not None:
        missing = set(source.files) - {fixture["name"] for fixture in fixtures}
        if missing:
            raise RuntimeError(f"{source.repository}/{source.directory}: no {sorted(missing)}")
    return fixtures


def download(source: Source, output_root: pathlib.Path) -> int:
    target_directory = output_root / source.repository / source.directory
    target_directory.mkdir(parents=True, exist_ok=True)

    fixtures = list_fixtures(source)
    for fixture in fixtures:
        name = fixture["name"]
        path = f"{source.repository}/{source.directory}/{name}"
        content = fetch(
            f"https://raw.githubusercontent.com/{source.repository}"
            f"/{source.commit}/{source.directory}/{name}"
        )
        if git_blob_sha1(content) != fixture["sha"]:
            raise RuntimeError(f"{path}: content does not match the listed blob")
        if name.endswith(".json"):
            json.loads(content)

        target = target_directory / name
        temporary = target.with_name(target.name + ".part")
        temporary.write_bytes(content)
        temporary.replace(target)
        print(f"{path}@{source.commit[:10]}: {len(content)} bytes")
    return len(fixtures)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=pathlib.Path, default=OUTPUT_ROOT)
    arguments = parser.parse_args()

    total = sum(download(source, arguments.output) for source in SOURCES)
    print(f"{total} files into {arguments.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
