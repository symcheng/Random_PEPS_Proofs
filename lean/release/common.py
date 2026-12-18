"""Source and evidence validation shared by the public v1.0 tools."""

from __future__ import annotations

import csv
import hashlib
import io
from pathlib import Path, PurePosixPath
import re
import sys

TOOLS = Path(__file__).resolve().parent
LEAN = TOOLS.parent
ROOT = LEAN.parent
sys.path.insert(0, str(LEAN))
import check_coverage as coverage
from StarCertificate import verify as star

VERSION = "1.0"
INPUTS_DIGEST = "f77ad31ba2cffbf1926907e3064379c04db6ea4340c66b6ebbeda259f8dcc835"
STANDARD = frozenset(("propext", "Classical.choice", "Quot.sound"))
SPIN_DIRS = ("CheckerboardSevenBlockGenerated", "CheckerboardSevenSpinGenerated")
BANNED = re.compile(r"(?<![\w'])(?:sorry(?:Ax)?|admit|axiom|native_decide)(?![\w'])")
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import\s+([\w.]+)", re.M)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for buf in iter(lambda: src.read(1024 * 1024), b""):
            h.update(buf)
    return h.hexdigest()


def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def table(path, header, items):
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(header)
        w.writerows(items)


def write_hashes(path, files):
    with path.open("w", encoding="utf-8", newline="\n") as f:
        for name, value in sorted(files.items()):
            f.write(f"{value}  {name}\n")


def read_hashes(path):
    data = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        value, sep, name = line.partition("  ")
        p = PurePosixPath(name)
        require(sep and re.fullmatch("[0-9a-f]{64}", value) and name and
                "\\" not in name and not p.is_absolute() and ".." not in p.parts
                and name == p.as_posix() and name not in data, f"Bad manifest entry {line}")
        data[name] = value
    require(data, f"Empty hash manifest {path.name}")
    return data


def checked_files(base, manifest):
    base = base.resolve()
    entries = read_hashes(manifest)
    for name, value in entries.items():
        f = base / name
        require(f.is_file() and f.resolve() == f and sha(f) == value,
                f"Missing file, symlink or SHA-256 mismatch for {name}")
    return entries


def inputs(root=ROOT):
    src = root / "lean/release/inputs.sha256"
    require(sha(src) == INPUTS_DIGEST, "The snapshot differs from the reviewed v1.0 inputs")
    return checked_files(root, src)


def main_map():
    main, _ = coverage.theorem_labels()
    reviewed = {**coverage.REVIEWED, coverage.CHECKERBOARD_LABEL: coverage.CHECKERBOARD_DECLARATIONS}
    require(len(main) == len(set(main)) == 14, "Expected 14 main-text theorem labels")
    mapped = {label: tuple("PEPSProofs." + n for n in reviewed[label]) for label in main}
    entries = [name for group in mapped.values() for name in group]
    require(all(mapped.values()) and len(entries) == len(set(entries)) == 66,
            "Expected 66 distinct declarations for the main text")
    return mapped


def project_targets():
    files = sorted(LEAN.glob("Checkerboard*Audit.lean"))
    require(len(files) == 358, "Missing checkerboard audit scripts")
    imports = {n for f in files for n in IMPORT.findall(f.read_text(encoding="utf-8"))
               if n.startswith("PEPSProofs.")}
    names = sorted(imports.union(star.THROUGH_SEVEN_TARGETS, coverage.BASELINE_TARGETS))
    require(len(names) == 397, "Unexpected target list")
    return [*names, "PEPSProofs", "Audit"]


def scan_code(text, name):
    """Lexical guard complementing the separate kernel axiom audit."""
    if not BANNED.search(text):
        return
    # Remove comments, retaining line numbers. Lean supports nested block comments.
    depth = 0
    for number, line in enumerate(io.StringIO(text), 1):
        i = 0
        code = []
        while i < len(line):
            if depth:
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    depth -= 1
                    i += 2
                    code.append(" ")
                else:
                    i += 1
            elif line.startswith("--", i):
                break
            elif line.startswith("/-", i):
                depth = 1
                i += 2
            elif line[i] == '"':
                # Skip quoted diagnostic text. A comment marker inside it must
                # not hide the rest of the line.
                i += 1
                while i < len(line) and line[i] != '"':
                    i += 2 if line[i] == "\\" else 1
                i += 1
                code.append(" ")
            else:
                code.append(line[i])
                i += 1
        match = BANNED.search("".join(code))
        require(not match, f"{name}:{number} contains {match and match[0]}")
    require(depth == 0, f"Unterminated comment in {name}")


def source_scan(groups):
    for layer, paths in groups:
        for name, path in sorted(paths.items()):
            require(path.is_file() and path.resolve() == path and path.stat().st_size,
                    f"Missing or invalid source {name}")
            data = path.read_bytes()
            if any(t in data for t in (b"sorry", b"admit", b"axiom", b"native_decide")):
                scan_code(data.decode("utf-8"), name)
            yield (layer, name, hashlib.sha256(data).hexdigest(), len(data))


def parse_axioms(value):
    require(value.startswith("[") and value.endswith("]"), f"Invalid axiom list {value}")
    items = [] if not value[1:-1].strip() else [s.strip() for s in value[1:-1].split(",")]
    xs = set(items)
    require(len(xs) == len(items) and xs <= STANDARD, f"Unexpected axiom set {value}")
    return ", ".join(sorted(xs))
