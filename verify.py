"""Verify a v1.1 checkout or a complete source ZIP offline, without running Lean."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
SNAPSHOT = "8c9f4031652aa3f5d51ad787e322eff5bf3552d8a35de94e36248a2734b5bdf3"
sys.dont_write_bytecode = True


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1 << 20), b""):
            h.update(data)
    return h.hexdigest()


def snapshot(root):
    """Verify the source manifest before importing any release tools."""
    manifest = root / "SHA256SUMS"
    require(manifest.resolve() == manifest and sha(manifest) == SNAPSHOT,
            "Unexpected v1.1 source manifest")
    files = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, sep, name = line.partition("  ")
        p = PurePosixPath(name)
        require(sep and re.fullmatch("[0-9a-f]{64}", digest) and name and name not in files and
                not p.is_absolute() and ".." not in p.parts and str(p) == name and "\\" not in name,
                "Invalid source manifest row")
        f = root / name
        require(f.resolve() == f and f.is_file() and sha(f) == digest, "Source mismatch: " + name)
        files[name] = digest
    return files


def check_checkout():
    files = snapshot(ROOT)
    sys.path.insert(0, str(ROOT / "lean" / "release"))
    import common
    import package

    require(files.keys() == package.publication().keys(), "Unexpected source selection")
    generated = ROOT / "generated"
    witnesses = common.read_hashes(ROOT / "GENERATED.sha256")
    require(len(witnesses) == 2170 and all(n.startswith("generated/") for n in witnesses),
            "Incomplete generated-file manifest")
    complete = generated.exists() or generated.is_symlink()
    if complete:
        require(generated.is_dir() and not generated.is_symlink(), "Invalid generated directory")
        common.checked_files(ROOT, ROOT / "GENERATED.sha256")
    sources = sorted(n for n in files if n.endswith(".lean"))
    if complete:
        sources.extend(n for n in witnesses if n.endswith(".lean"))
    for name in sources:
        common.scan_code((ROOT / name).read_text(encoding="utf-8"), name)
    package.check_evidence(ROOT / "evidence", generated if complete else None)
    package.public_tree(ROOT)
    summary = json.loads((ROOT / "evidence/summary.json").read_text(encoding="utf-8"))
    print(f"Verified {len(files):,} source and evidence hashes, both core builds and four joint audits.")
    if complete:
        print(f"Verified all {len(witnesses):,} generated certificate files.")
    else:
        print("Source-only checkout. Use --archive ZIP to include the generated certificates.")
    print(f"{summary['labels']}/15 main theorems, {summary['main_entries']} main entries, "
          f"{summary['supporting_entries']} supporting entries, {summary['modules']:,} modules.")
    print(f"Scanned {len(sources):,} Lean files for proof placeholders and project axioms. "
          "The recorded axiom lists use only propext, Classical.choice and Quot.sound.")
    print("Matched both SVGs, the HTML explorer, both source indexes and all 15 example paths.")
    return package, files, witnesses


def read_zip(path, prefix, expected, work):
    """Stream only the named entries. Never extract or execute code from the archive."""
    with zipfile.ZipFile(path) as archive:
        names = [prefix + "/" + name for name in sorted(expected)]
        require(archive.namelist() == names, "Unexpected, duplicate, missing or unordered ZIP member")
        total = 0
        for entry in archive.infolist():
            name = entry.filename[len(prefix) + 1:]
            mode = entry.external_attr >> 16
            total += entry.file_size
            require(stat.S_ISREG(mode) and stat.S_IMODE(mode) == 0o644 and
                    entry.compress_type == zipfile.ZIP_DEFLATED and not entry.flag_bits & 1 and
                    total <= 1 << 30, "Invalid or oversized ZIP member: " + name)
            h = hashlib.sha256()
            with archive.open(entry) as stream:
                target = None
                if name.startswith("generated/"):
                    dest = work / name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    target = dest.open("xb")
                try:
                    for data in iter(lambda: stream.read(1 << 20), b""):
                        h.update(data)
                        if target:
                            target.write(data)
                finally:
                    if target:
                        target.close()
            require(h.hexdigest() == expected[name], "Archive content mismatch: " + name)


def check_archive(path, package, files, witnesses):
    filename = package.NAME + ".zip"
    require(path.is_file() and 0 < path.stat().st_size <= 1 << 28, "Invalid archive size")
    digest = sha(path)
    for sidecar in {ROOT / (filename + ".sha256"), path.with_name(path.name + ".sha256")}:
        if sidecar.exists():
            require(package.read_hashes(sidecar) == {filename: digest},
                    "Archive checksum mismatch: " + str(sidecar))
    expected = {**files, **witnesses, "SHA256SUMS": SNAPSHOT, "verify.py": sha(ROOT / "verify.py")}
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        read_zip(path, package.NAME, expected, work)
        package.check_evidence(ROOT / "evidence", work / "generated")
    print(f"Matched all {len(expected):,} archive members and audited the generated certificates.")
    print(f"{digest}  {filename}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, metavar="ZIP", help="also check the full release ZIP")
    args = parser.parse_args()
    package, files, witnesses = check_checkout()
    if args.archive:
        check_archive(args.archive, package, files, witnesses)
    print("Offline verification passed. For a fresh Lean run use lean/flagship/rebuild.py.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        sys.exit(f"Verification failed: {error}")
