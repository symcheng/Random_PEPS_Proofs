"""Check the public source snapshot and, optionally, the complete v1.0 release offline."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "lean" / "release"))

from common import checked_files, read_hashes, require, sha
import checker_audits
import diagram
import package
import verify_release

SNAPSHOT = "309162cedd775a474bf8e0438b60c786d2ed7c26e57bfe460ea79d392004d201"
ZIP_BYTES = 37_605_988
ZIP_SHA256 = "c35846ba938d4b7876fe7b5b4bda94878d688143f467b8f507fca21723b296df"


def check_source_evidence(evidence):
    # Reuse the release checks that do not need the generated numerical witnesses.
    verify_release.check_tools(evidence, archived=True)
    verify_release.check_test_logs(evidence / "project" / "tests")
    checker_audits.verify(evidence / "project" / "checkerboard")
    runs = json.loads(package.read(evidence / "runs.json"))
    package.check_runs(runs)
    receipts = read_hashes(evidence / "coordinated.sha256")
    require(set(receipts) == package.evidence_files() | package.supporting_files(),
            "Incomplete second audit")
    package.distinct_runs(package.compare_files(evidence, evidence / "coordinated", receipts))
    package.check_shared(evidence)
    support = package.check_support(evidence, runs)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        counts = verify_release.check_paper(evidence / "joint" / "paper", work)
    return (*counts, support["named_theorems"])


def check_checkout():
    manifest = ROOT / "SHA256SUMS"
    require(sha(manifest) == SNAPSHOT, "Unexpected v1.0 source manifest")
    files = checked_files(ROOT, manifest)
    archive = package.NAME + ".zip"
    require(read_hashes(ROOT / (archive + ".sha256")) == {archive: ZIP_SHA256},
            "Unexpected v1.0 ZIP checksum")

    evidence = ROOT / "evidence"
    generated = ROOT / "generated"
    if generated.exists() or generated.is_symlink():
        require(generated.is_dir() and not generated.is_symlink(), "Invalid generated directory")
        witnesses = package.generated_files(generated)
        summary = package.check_evidence(evidence, generated)
        entries = summary["main_entries"]
        references = summary["direct_uses"]
        pairs = summary["parameter_pairs"]
        results = summary["extended"]["named_theorems"]
        print(f"Verified all {len(witnesses):,} files in generated/ against the audit records.")
    else:
        entries, references, pairs, results = check_source_evidence(evidence)
        print("Source checkout without generated/. Use --archive ZIP to include generated files.")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        diagram.write(evidence, work)
        for name in package.MAPS:
            require(sha(work / name) == files[name], f"Regenerated file differs: {name}")

    print(f"Checked {len(files):,} files and compared the two recorded audits.")
    print(f"{entries} main entries, {references} direct references, {pairs} parameter pairs, "
          f"{results} supporting results. Maps and indexes match.", flush=True)
    return files


def check_archive(path, files):
    # Bound memory even for a wrong input. Extract only the verified release bytes.
    with path.open("rb") as stream:
        data = stream.read(ZIP_BYTES + 1)
    require(hashlib.sha256(data).hexdigest() == ZIP_SHA256,
            f"Expected the original {package.NAME}.zip release asset")
    with tempfile.TemporaryDirectory() as folder:
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            archive.extractall(folder)
        tree = Path(folder) / package.NAME
        manifest = read_hashes(tree / "SHA256SUMS")
        require(all(manifest.get(k) == h for k, h in files.items()),
                "The repository and the release have different inputs")
        subprocess.run([sys.executable, "-B", "lean/release/package.py", "check"],
                       cwd=tree, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, metavar="ZIP",
                        help="also check the release ZIP including generated certificates")
    args = parser.parse_args()
    files = check_checkout()
    if args.archive is not None:
        check_archive(args.archive, files)
    print("Offline checks passed. A fresh Lean build requires the two replay commands.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed: {error}")
