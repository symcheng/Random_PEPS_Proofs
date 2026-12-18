# Reproducing the main-text Lean proofs

Start at the project root containing `SHA256SUMS`. In the Git repository, run
`python3 -B verify.py` to verify the sources, the two archived runs and the maps.
If `generated/` is present at that root, the same command checks all 2,170
generated files. From a full Git checkout, `python3 -B lean/release/package.py check`
also runs this check and requires `generated/`. A clean checkout can rebuild the
files from the pinned inputs.
The v1.0 release ZIP includes these files. Section 1 describes its strict check.

The [index](../theorem_index.tsv) contains labels and line ranges from the
10 December 2026 reference. The manuscript is separate from this distribution.
Read the [statement review](../MAIN_THEOREMS.md) before interpreting the count
of 14 theorem labels. It explains the conditional hypothesis in `thm:A`, the
Gaussian estimates that discharge the intermediate assumptions at bond dimension
five, and the scope of the arithmetic and sampling models. The statement
correspondence is a mathematical review. Lean checks the formal statements.

## 1. Check a downloaded copy offline

Compare the SHA-256 of the ZIP with a trusted copy of the detached checksum.
For example, in the download directory on Linux, run
`sha256sum -c PEPSProofs-v1.0.zip.sha256`. On macOS use
`shasum -a 256 -c PEPSProofs-v1.0.zip.sha256`. The checksums detect corruption.
They provide no signature or independent evidence of authorship.

Use a fresh extraction. The file manifest is exhaustive, so additional files
such as `.DS_Store`, a build directory or a Python bytecode cache will fail
the check. The commands use Python 3.9 or later and its standard library.

```sh
python3 -B lean/release/package.py check
```

This [package check](package.py) validates the file list, input snapshot,
generated source digests, two sets of proof records, diagrams and internal
links. It runs the checks in [verify_release.py](verify_release.py). These
recompute tables from stored logs and check that the sources and compiled-object
receipts agree. Offline checking trusts the archived Lean output. For example,
the six auxiliary numeric checks have stored logs. Their exit codes are checked
when the programs are actually run during the next procedure.

## 2. Rebuild the entire proof

Use a Linux environment with UTF-8, LF line endings, Git, Python ≥ 3.9 with
assertions enabled, a C++17 compiler supporting `unsigned __int128`, and
Lean **4.36.0-rc1** with Lake. The default compiler is `c++`. To select a
different one, set `CXX`. Use the [pinned toolchain](../lean-toolchain)
through elan or supply matching `lean` and `lake` executables on `PATH`.

The first run needs network access to fetch missing dependencies and curl to
download the mathlib cache. The [Lake lockfile](../lake-manifest.json) fixes all
14 external Git revisions. Keep the destination outside the extracted directory.
It must not exist yet. Reusing project objects, previous logs or the shipped
generated source would defeat a clean replay.

```sh
python3 -B lean/release/replay.py ../PEPSProofs-fresh --jobs 4 --threads 8
python3 -B lean/release/refinements.py ../PEPSProofs-fresh
```

Run both commands from the same project root. The first compiles the
core and checks its evidence. The second reads the two extra Lean sources from the original directory
and the checked core sources, tools and objects from the new build. It
compiles the eight supporting modules in a fresh system temporary directory
and checks their dependency paths and the enlarged inventory.

The two numbers are an example. `--threads` sets `LEAN_NUM_THREADS` during
the build. `--jobs` bounds the number of simultaneous audit or certificate
processes, which are separate Lean processes with their own memory use.
The full verification is a large server workload. Allow space for the
external checkouts, their builds and the project output. For measured elapsed
times and disk usage of the reference run, inspect `evidence/runs.json`.
The figures are observations on a shared host. They are not resource limits.
The full replay sets no Lean memory cap.

For a background run with an existing trusted collection of external
dependencies, substitute the directory containing the 14 matching Git
checkouts for the last argument below. Run from the extracted root.

```sh
nohup sh -c '
  python3 -B -u lean/release/replay.py ../PEPSProofs-repeat \
    --jobs 4 --threads 8 --packages /path/to/trusted/.lake/packages &&
  python3 -B -u lean/release/refinements.py ../PEPSProofs-repeat
  rc=$?
  printf "%s\n" "$rc" > ../PEPSProofs-repeat.exit
  exit "$rc"
' > ../PEPSProofs-repeat.log 2>&1 </dev/null &
```

- `--packages` copies the external checkouts including existing dependency
  builds and symbolic links. It skips the explicit cache download. The audit
  checks each Git HEAD and tracked-file status. Supply only trusted external
  binaries and checkouts with intact Git metadata.
- `--no-cache` skips the explicit mathlib cache download. Missing packages
  still require Git access. The replay disables Lake's general artifact cache
  and clears inherited project import paths.
- Check both exit statuses and the final messages `Clean replay complete` and
  `Supporting checks complete`. Audit output appears under `evidence/` in the
  new directory. For a retry of the second stage alone, use its `--output`
  option with a new directory to keep old diagnostics.
  A failed destination remains available for diagnosis. Use a new path on
  retry. Running `lake build` by itself checks only the default targets.

### What the two stages check

1. [Prepare the input tree](replay.py) from the [2,504-file manifest](inputs.sha256).
   This includes the theorem index, 2,454 Lean files, the build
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

The 28 named supplementary theorems are checked separately by
[CostBounds](CostBounds.lean), [Grouping](Grouping.lean),
[Measurement](Measurement.lean), [SuccessEvents](SuccessEvents.lean) and
[JointSampling](JointSampling.lean). The second stage adds 10 results
about sparse sampling and 22 about finite register programs. Their axiom
lists accompany the extended inventory.
The checkerboard checks cover 2,614 printed entries and 29,358 required
direct references. These are counts of checks, which may repeat a declaration.

## 3. Trace a dependency

Open `DEPENDENCIES.html` in a browser. Its data are embedded and the page makes
no network requests. Pick a paper label, then an entry. Expand the source locations
and the type printed by Lean. The upper list shows
direct references. The lower search finds shortest reference paths to project
modules. Both types and proof terms can contain references. Pure imports do
not imply a reference. The search stops at external library declarations.
Use the language button to switch between English and Chinese.

Choose **View supporting results** for a separate view of the seven proof
files and their 60 named results. Open the selected Lean proof or the whole
source file. In this view the first steps listed come from the retained
shortest paths. They are examples. The complete list of direct project
references is available in the main view for the 66 core entries.

The two printable SVGs use the same index as the explorer. The top 14 rows
show a direct theorem reference for each manuscript label. The seven rows
below the numerical certificates show one first step per supporting file.
The label under each of those steps distinguishes a theorem from a constant.
Each mark represents one of the 66 main entries or 60 supporting results in
the order of `ENTRY_POINTS.tsv` or `SUPPORTING.tsv`. The dark mark identifies
the example in that row. Keep `DEPENDENCIES.html` in the same directory as the
SVG and open the SVG in a browser to follow the links.

`PROOF_PATHS.md` extends each main example into a chain of theorems with
links to the source files. The command-line search takes the label and part
of a module name.

```sh
python3 -B lean/release/routes.py thm:A Cavity
python3 -B lean/release/routes.py fd:thm:fivefull FrontierGaussianLocalBounds
python3 -B lean/release/routes.py ext:thm:checkerboardsixqubits SevenPolygonCertificate
```

Pass `--evidence ../PEPSProofs-fresh/evidence` to read a new run. Each entry
has one retained shortest path per reached module. Several shortest paths are
possible. The result is a witness to use, with no claim of logical necessity.

Read the **declaration** at the end of a path as well as the module name.
For an equation lemma such as `Endpoint.ofBasis.eq_1`, Lean records a module
that generated the lemma while unfolding the definition. Several modules
can generate it. In the full audit the path from `fiveFullTorus` to
`CheckerboardStartingEndpoint` ends at that equation for
[`Endpoint.ofBasis`](../PEPSProofs/FrontierHaarBoundary.lean#L30).
The path shows a shared definition. It gives no evidence that the bond-five
proof uses a checkerboard sampling theorem.

| Archive path | Contents |
|---|---|
| `ENTRY_POINTS.tsv` | Reference line ranges, source files and declaration lines for all 66 entries |
| `SUPPORTING.tsv` | Source positions and axiom sets for all 60 supporting results |
| `evidence/joint/paper/statements.md` | Lean's printed types for all 66 reviewed entries |
| `evidence/joint/paper/theorems.tsv` | Each label, entry and transitive axiom set |
| `evidence/joint/paper/direct-uses.tsv` | Direct project references and declaration kind |
| `evidence/joint/paths.tsv` and `reachability.tsv` | Parent pointers, depths, module membership and counts |
| `evidence/joint/imports.tsv` | Module imports, kept separate from proof references |
| `evidence/joint/inventory.tsv` | Count of declarations, theorems and private theorems by module |
| `evidence/joint/paper/parameters.tsv` | The 105 distinct parameter checks and their axiom sets |
| `evidence/joint/tables.tsv` | Counts and digests of the eight star families |
| `evidence/project/checkerboard/` | Audit sources identified by digest, required edges, spin pairs and logs |
| `evidence/project/compilations.tsv` and `evidence/joint/star-build.tsv` | Source and object digests in the project and certificate builds |
| `evidence/refinements/theorems.tsv` | Axioms of the 28 original and 32 further supporting results |
| `evidence/refinements/paths.tsv` | Shortest path records for the 60 supporting roots |
| `evidence/refinements/inventory.tsv` | Counts in the extended audit, including private declarations |
| `generated/lean/` and `generated/stars/` | Reference copies of the checked sources and integer tables |

The [bond-seven proof](../PEPSProofs/CheckerboardSevenPolygonCertificate.lean)
uses the [directional counting argument](../PEPSProofs/CheckerboardSevenPolygonPacked.lean).
One auxiliary comparison, `check_seven_bond_windows.py`, mentions unproved
lengths 20–106 for a different route through `PolygonCounts`. No such
assumption occurs in the joined theorem. Its spin audit checks 148 parents,
11,026 pairs, 1,975,004 terms and 247,296 blocks.

The combined coverage log also reports existing appendix reuse checks. The
release denominator counts only the 14 main-text theorem environments.

## 4. Inspect the two builds

The archived runs used a reference file to enumerate labels. This release
replaces it with [theorem_index.tsv](../theorem_index.tsv) and updates the
coverage reader and its tests. [The provenance check](provenance.py) pins the
original input and tool receipts. It replaces the index and two
coverage scripts' manifest entries with their three original name and hash
pairs in memory. This reconstructs the entire original input digest without
opening the reference file. All 2,501 other inputs, including 2,454 Lean
files, must match. Only `common.py`,
`verify_release.py` and `inputs.sha256` have new hashes in the 20-file
audit tool list. It checks those three public hashes separately. The archived
logs and all Lean sources are unchanged.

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
digests. These are observations for the recorded builds. The public replay
checks fresh objects against its own build and makes no assumption that object
bytes are portable between systems.

The 17 offline package tests can also be run from `lean/release` using
`python3 -B -m unittest test_package`. The 37 project and 20 core release tests
are part of the fresh build.

To reproduce the maps or repack a full copy, choose fresh destinations.
Repacking requires the complete `generated/` directory at the project root.

```sh
python3 -B lean/release/diagram.py ../PEPSProofs-maps
python3 -B lean/release/package.py pack ../PEPSProofs-copy
```

The first command generates the maps, paths and index for byte comparison.
The links in `PROOF_PATHS.md` are relative to the complete package root.
Follow them there or in the full copy produced by the second command.

A new ZIP uses the map revision date (18 December 2026) for all entries,
with fixed file permissions and entry order. The manuscript date remains
10 December 2026. The compressed bytes can depend on the compression library.
In the release ZIP, `SHA256SUMS` covers every file except itself. For code licensing, the paper's retained
rights and pinned dependency revisions, see [THIRD_PARTY.md](../THIRD_PARTY.md).
