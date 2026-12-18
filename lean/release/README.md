# Reproducing the v1.1 Lean proofs

Run commands from the directory containing `verify.py`. Start with the [15-label review](../MAIN_THEOREMS.md), [guide to the new proofs](../flagship/README.md) or [evidence directory](../../evidence/README.md). The manuscript is separate.

## 1. Check the archive and evidence offline

The full asset is `PEPSProofs-v1.1.zip`. Place its checksum file beside it, then verify before extracting. On macOS use `shasum -a 256 -c PEPSProofs-v1.1.zip.sha256` in place of `sha256sum`.

```sh
sha256sum -c PEPSProofs-v1.1.zip.sha256
unzip PEPSProofs-v1.1.zip
cd PEPSProofs-v1.1
python3 -B verify.py
```

The same command works in a Git checkout. Python 3.9 or later and its standard library suffice. The verifier hashes the shared files, scans the Lean sources for proof placeholders and project axioms, checks the archived core and joint audits, reconstructs all 73 worker outputs, checks internal links and regenerates all six maps and indexes for byte comparison. With `generated/` present, it also verifies 2,170 generated files. Without them it checks the published records and generator inputs.

To compare a ZIP with a separate checkout, run `python3 -B verify.py --archive /path/to/PEPSProofs-v1.1.zip` in the checkout. This checks the checksum when available, the exact ordered file list, every member's hash and the numerical witnesses. The checker reads the compressed entries without executing any code from that ZIP. Digests detect differences relative to a trusted copy. They provide no signature or independent evidence of authorship.

For a readable copy of the combined Lean output, export the [recorded log set](../../evidence/worker-logs.sha256). Use a new directory.

```sh
python3 -B lean/flagship/receipts.py ../PEPSProofs-logs
python3 -B lean/flagship/replay.py collect ../PEPSProofs-audit ../PEPSProofs-logs
```

The second command compares each worker file with its recorded digest and recomputes the joint tables from the recovered logs. A reader who has the manuscript can optionally run `python3 -B lean/flagship/replay.py compare /path/to/flagship.tex`. It hashes the 15 theorem environments in order after removing comments and normalizing whitespace, nonbreaking spaces and one typesetting wrapper. [Statement hashes](../flagship/statements.sha256.tsv) detect textual drift. The [mathematical review](../MAIN_THEOREMS.md) describes how the prose corresponds to Lean.

## 2. Rebuild the entire proof

Use x86-64 Linux with UTF-8, LF line endings, symlinks, Git, Python 3.9+ with assertions enabled, and a C++17 compiler supporting `unsigned __int128`. Set `CXX` to override `c++`. Install the [pinned Lean toolchain](../lean-toolchain) with Lake using elan, or supply matching binaries on `PATH`. The recorded build used Lean 4.36.0-rc1, commit `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`. Leave room for thousands of files and open descriptors. A soft limit of 8,192 descriptors worked in the recorded environment.

The first run needs Git access for any missing dependencies and curl for the mathlib cache. The [Lake lockfile](../lake-manifest.json) pins all 14 external repositories. Choose a new, nonexistent output path outside the source directory.

```sh
python3 -B -u lean/flagship/rebuild.py ../PEPSProofs-fresh --jobs 4 --threads 8
```

The [driver](../flagship/rebuild.py) prepares the audited sources, builds the base in `core/`, checks the supporting proofs, compiles all additions and reruns the joint audit, direct references and exact comparison count. Success requires the final line beginning `Verified v1.1 with Lean. 15/15 labels` and a zero exit status. An intermediate 14-label result belongs to the archived core. The default Lake targets alone cover only part of this process.

| Directory under the new destination | Contents |
| --- | --- |
| `core/lean/.lake/` | Dependency builds, project objects and regenerated numerical witnesses |
| `core/evidence/` | Core and supporting proof records |
| `input/` | Isolated input for the 71-command joint audit |
| `output/logs/` | Worker output, including `AuditAll.log` and `Parameter105.log` |
| `output/reports/` | Fresh Lean type, direct-reference and comparison-count reports |
| `audit/` | Newly computed joint summary, digests and tables |

This is a server workload. `--threads` sets the Lean thread count during the Lake build. `--jobs` bounds the number of concurrent certificate or module checks. Each can run a separate Lean process. The [core timings and disk usage](../../evidence/runs.json) and [joint worker timings](../../evidence/runs.tsv) are observations on shared hardware. The driver sets no Lean memory cap.

For a background job with trusted external dependencies, substitute their existing `.lake/packages` path below. Check the exit file as well as the log. Failed runs keep their diagnostics.

```sh
nohup sh -c '
  python3 -B -u lean/flagship/rebuild.py ../PEPSProofs-repeat \
    --jobs 4 --threads 8 --packages /path/to/trusted/.lake/packages
  status=$?
  printf "%s\n" "$status" > ../PEPSProofs-repeat.exit
  exit "$status"
' > ../PEPSProofs-repeat.log 2>&1 </dev/null &
```

- `--packages` copies the external checkouts, symlinks and prebuilt dependencies, then skips the explicit mathlib cache fetch. Use trusted builds with intact Git metadata. The audit checks revisions and tracked-file status.
- `--no-cache` skips the explicit mathlib cache download. Lake can still need network access for missing repositories.
- `--reuse-core ../PEPSProofs-fresh/core` selects an existing build for a shorter replay. Use a new destination and omit the other cache options. This recompiles the additions and supporting modules and runs the complete joint audit. It leaves the existing 4,236 base modules in place. Every reused project and certificate object must match its pinned digest. Use a full build to regenerate those objects from source.

## 3. What runs at each stage

### Pinned core and supporting proofs

1. [Prepare the input tree](replay.py) from the [2,504-file manifest](inputs.sha256).
   This includes the v1.0 core index, 2,454 Lean files, the build
   configuration, generators and their data. The top-level Lean and Python files under
   `lean/release/` are also copied. The project and joint audits record the
   same 20 core audit hashes, including the manifest. The supporting audit
   records separate hashes in `evidence/refinements/inputs.sha256`.
2. Generate the 467 bond-seven spin and block modules. Build 397 explicit roots
   plus `PEPSProofs` and `Audit`, including their dependencies. Require an
   actual compilation trace for each of 2,541 project modules. Validate
   [Audit.lean](../Audit.lean), the [47 checks](Contracts.lean), the extra
   theorems, six auxiliary programs and the 37 project and 20 release unit tests.
   Execute each of the 358 checkerboard audits in a fresh temporary directory.
3. Compile the [integer generator](../StarCertificate/export.cpp), regenerate
   the eight tables, and compare the 211,281 integer rows and all witness
   sources to the reviewed digests. [Compile](../StarCertificate/verify.py)
   the 1,695 certificate modules, including 1,674 generated witnesses.
   [ThroughSeven](../StarCertificate/ThroughSeven.lean) closes the last case.
4. [Check the joint theorem](paper.py) with the freshly built objects in the
   search path, and check its 105 specializations. The universal theorem covers
   every integer pair with D ≥ 6 and p ≥ 2. The finite checks do not define the
   range. The two-stage [audit](audit.py) checks that inputs, object hashes,
   dependency revisions and search paths stay consistent.
5. [Inventory](Inventory.lean) the 4,236 compiled project and certificate
   modules, including definitions and private theorems. Reject any new
   project axiom or transitive axiom outside `propext`, `Classical.choice`
   and `Quot.sound`. [Trace](Paths.lean) actual references and check the sources
   for placeholders. The 4,628 source entries consist of 2,454 project files,
   467 spin files, 1,695 certificate files, nine Lean checks and three generated
   drivers. Twenty-one handwritten certificate files occur in both the project
   and the generated copy. They are compared byte for byte.
6. [Recheck the supporting proofs](refinements.py) against the recorded
   dependencies and freshly built objects. The second stage compiles the
   regression checks, five supporting files from the core and two more files
   for [sparse sampling](refinements/SparseRates.lean) and
   [arithmetic programs](refinements/Registers.lean). It scans those eight files
   and the new driver. It requires an extended inventory of 4,244 modules,
   including the same counts for the original 4,236 modules. It audits the
   60 named supporting results and traces their actual reference paths.

The 28 original supporting theorems are checked separately by
[CostBounds](CostBounds.lean), [Grouping](Grouping.lean),
[Measurement](Measurement.lean), [SuccessEvents](SuccessEvents.lean) and
[JointSampling](JointSampling.lean). The second stage adds 10 results
about sparse sampling and 22 about finite register programs. Their axiom
lists accompany the extended inventory.
The checkerboard checks cover 2,614 printed entries and 29,358 required
direct references. These are counts of checks, which may repeat a declaration.

### Joint verification

The [flagship worker](../flagship/worker.py) rechecks 2,568 project files, nine IR signatures and 1,695 certificate artifacts before and after compilation. The project search path is a fresh directory populated only from these lists. The worker compiles 57 `LowCorner` modules, two public interfaces, eight supporting modules and two audit tools. The 69 builds plus `Parameter105.lean` and [AuditAll.lean](../flagship/AuditAll.lean) give 71 commands.

The mathematical inventory covers 4,303 modules. It includes 59 additions to the 4,244-module extended base. The two audit tools and standalone drivers are outside this count. [Report.lean](../flagship/Report.lean) extracts types and direct dependencies of the 127 named theorems. [CountComparisons.lean](../flagship/CountComparisons.lean) verifies the size of the finite low-dimensional check. Both additional outputs are compared with their archived logs.

## 4. Trace a dependency

Open [the explorer](../../DEPENDENCIES.html) locally in a browser. Its data are embedded and the page makes no network requests. Select a label and an entry, then open the type printed by Lean. A reference is a constant that occurs in a declaration's type or value. An import alone creates no edge. The first list shows the direct project references. The lower search shows one shortest witness per reached project module. Traversal stops at external libraries.

The two printable SVGs use the same index. Their top 15 rows show one direct theorem reference for each manuscript label. The seven rows below the numerical checks show one direct reference per supporting file. Each mark represents a main or supporting entry. Keep both SVGs next to the HTML file to follow their links locally. [Proof paths](../../PROOF_PATHS.md) gives one chain per label as Markdown.

```sh
python3 -B lean/flagship/replay.py route fd:thm:lowcorner LowCornerTableCheck
python3 -B lean/flagship/replay.py route ext:thm:fullobservables UniformFrontierActual
python3 -B lean/flagship/replay.py route ext:thm:checkerboardsixqubits SevenPolygonCertificate
```

The [bond-seven proof](../PEPSProofs/CheckerboardSevenPolygonCertificate.lean)
uses the [directional counting argument](../PEPSProofs/CheckerboardSevenPolygonPacked.lean).
One auxiliary comparison, `check_seven_bond_windows.py`, mentions unproved
lengths 20–106 for a different route through `PolygonCounts`. No such
assumption occurs in the joined theorem. Its spin audit checks 148 parents,
11,026 pairs, 1,975,004 terms and 247,296 blocks.

## 5. Provenance of the core

The two base runs read a separate manuscript to enumerate labels. The v1.0
public tools use a [fixed core index](../theorem_index.tsv) and adjusted
coverage reader and tests. [The provenance check](provenance.py) pins the
original input and tool receipts. It replaces the index and two
coverage scripts' manifest entries with their three original name and hash
pairs in memory. This reconstructs the entire original input digest without
opening the reference file. All 2,501 other inputs, including 2,454 Lean
files, must match. Only `common.py`,
`verify_release.py` and `inputs.sha256` have new hashes in the 20-file
audit tool list. It checks those three public hashes separately. The archived
core logs and all core Lean sources are unchanged.

A fresh replay checks its own complete input and tool manifests. It checks
the label mapping against the index. Verifying how those labels correspond
to the original text remains a separate mathematical review.

The timing fields in `evidence/runs.json` distinguish process lifetimes from
the first and last output files of each stage. A process can spend time waiting
for its prerequisites. The artifact intervals use modification times at
one-second resolution. Parallel intervals overlap and should not be added
together. The supporting checks have separate start and finish times in
`evidence/refinements/run.json` and `evidence/coordinated/refinements/run.json`.

The archived tables come from the recorded sequential replay. A separate coordinated
build compiled the numerical witnesses and the project concurrently, using
two independent builds of the 81 project modules needed by those witnesses.
Their matching object digests are in `evidence/shared-base.sha256`. The final
nine certificate modules were compiled after both streams joined. The second
schedule uses the same Lean toolchain, source manifest and external dependencies.
Both builds began with empty project output trees.

`evidence/coordinated.sha256` lists the files of the coordinated audit. Identical
files are stored once, at their normal paths under `evidence/`. Any differing
unit-test timings and supporting run timestamps are retained under `evidence/coordinated/`. The package check
requires exact equality for the proof records, including the compiled-object
digests. The flagship worker requires the archived object digests for the base it
loads. Use the recorded Linux toolchain for byte-level reproducibility.

## 6. Check the distribution tools

```sh
python3 -B lean/flagship/test_flagship.py
(cd lean/release && python3 -B -m unittest test_package test_release test_checker_audits)
python3 -B lean/release/diagram.py ../PEPSProofs-maps
python3 -B lean/release/package.py pack ../PEPSProofs-copy
```

Use fresh destinations. The first two commands exercise the evidence parsers, rejection cases and packaging checks. The maps command writes two SVGs, the HTML explorer, one Markdown file and two TSV indexes. Use their links from a full copy of the project. Repacking requires `generated/` and produces a checked directory, a ZIP and a SHA-256 sidecar.

The ZIP uses sorted filenames, fixed permissions and the map revision date, 18 December 2026. Compression libraries can produce different compressed bytes. [SHA256SUMS](../../SHA256SUMS) covers the shared source files, documentation, maps, receipts and [generated-file manifest](../../GENERATED.sha256). The verifier pins the digest of `SHA256SUMS`. The external ZIP checksum covers the whole archive including `verify.py` and `SHA256SUMS`. See the [license and dependency notices](../THIRD_PARTY.md).
