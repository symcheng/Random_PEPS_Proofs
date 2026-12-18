"""Build or verify the v1.0 source distribution. No network access or Lean run."""

from __future__ import annotations

import argparse
from datetime import datetime
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True

import audit
import checker_audits
from common import (LEAN, ROOT, VERSION, inputs, read_hashes, require,
                    rows, sha, star, write_hashes)
import diagram
import material
import paper
import provenance
import refinements
import verify_release as verify

NAME = "PEPSProofs-v" + VERSION
# These are offline tools and documents. Tool hashes for the Lean runs are
# separately fixed by each run's project/tools.sha256 and joint/tools.sha256.
PUBLIC = ("MAIN_THEOREMS.md", "THIRD_PARTY.md", "LICENSE", "release/README.md",
          "release/diagram.py", "release/explorer.html.in", "release/package.py",
          "release/test_package.py", "release/provenance.py", *refinements.SOURCE)
MAPS = ("DEPENDENCIES.svg", "DEPENDENCIES-zh.svg", "DEPENDENCIES.html",
        "PROOF_PATHS.md", "ENTRY_POINTS.tsv", "SUPPORTING.tsv")
SUMMARY = {"theorem_labels": 14, "main_entries": 66, "parameter_pairs": 105, "modules": 4236,
           "checkerboard_audits": 358, "source_scan": 4628, "statement_tests": 47,
           "supplemental_theorems": 28}
EXECUTIONS = ("coordinated", "command")


def read(path):
    return path.read_text(encoding="utf-8")


def exact_files(folder, expected):
    actual = verify.regular_files(folder)
    require(actual == set(expected),
            f"Unexpected or missing files in {folder.name}: {sorted(actual ^ set(expected))[:6]}")


def source_files():
    """An explicit allowlist. Never add a checkout's untracked notes or build products."""
    files = {name: ROOT / name for name in inputs()}
    files.update({"lean/" + name: LEAN / name for name in audit.tool_hashes()})
    files.update({"lean/" + name: LEAN / name for name in PUBLIC})
    require(len(files) == 2504 + 20 + len(PUBLIC), "Source selection drift")
    return files


def generated_files(folder):
    spin = material.spin_sources(folder / "lean")
    stars = material.star_sources(folder / "stars")
    paths = {"lean/" + name: f for name, f in spin.items()}
    paths.update({"stars/" + name: f for name, f in stars.items()})
    for family in star.STARS:
        name = family + ".rows"
        paths["stars/" + name] = folder / "stars" / name
    # The pre-generated copy is a source-only reference. Compiled artifacts
    # and auxiliary files produced by fresh local builds have no place here.
    exact_files(folder, paths)
    return paths


def evidence_files():
    base = {"project/" + name for name in (
        "tools.sha256", "objects.sha256", "compilations.tsv", "dependencies.json",
        "lean-version.txt", "Audit.log", "project.json")}
    base.update("project/" + stem + ".log" for stem in audit.GUARDS)
    base.update("project/tests/" + key + ".log" for key in (*audit.EXTRA_CHECKS, "project", "release"))
    base.update("project/checkerboard/" + name for name in (
        "checker-audits.tsv", "checker-axioms.tsv", "checker-edges.tsv", "spin-pairs.tsv", "receipts.tsv"))
    audits, _ = checker_audits.catalog()
    base.update("project/checkerboard/logs/" + checker_audits.log_name(a) for a in audits)
    base.update("joint/" + name for name in (
        "tools.sha256", "project.sha256", "stars.sha256", "star-build.tsv", "tables.tsv",
        "imports.tsv", "InventoryRun.lean", "modules.txt", "roots.txt", "inventory.tsv",
        "Paths.log", "reachability.tsv", "paths.tsv", "source-scan.tsv", "inventory.json"))
    base.update("joint/" + stem + ".log" for stem in audit.JOINT_GUARDS)
    base.update("joint/paper/" + name for name in (
        "Report.lean", "Report.log", "Parameter105.lean", "Parameter105.log",
        "theorems.tsv", "direct-uses.tsv", "parameters.tsv", "statements.md", "coverage.log", "labels.json"))
    return base


def check_shared(evidence):
    """The overlapping schedule compiled the star prerequisites twice."""
    parents = {}
    for link in rows(evidence / "joint/imports.tsv"):
        parents.setdefault(link["module"], []).append(link["imports"])
    todo = ["PEPSProofs." + key for key in star.STAR_IMPORTS]
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(parents.get(name, []))
    require(len(seen) == 81, "Different star prerequisites")
    objects = read_hashes(evidence / "project/objects.sha256")
    shared = {p: h for p, h in objects.items() if p.split(".", 1)[0].replace("/", ".") in seen}
    require(shared == read_hashes(evidence / "shared-base.sha256"), "Shared base mismatch")


def copy_files(files, destination):
    for name, f in sorted(files.items()):
        require(f.is_file() and f.resolve() == f, f"Non-regular input {name}")
        path = destination / name
        require(not path.exists() and not path.is_symlink(), f"Duplicate destination {name}")
        path.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(f, path)


ARTIFACTS = {
    "coordinated": {"prerequisites_repeat": 81, "project_build": 2460, "stars": 1686,
                    "join": 9, "project": 2, "joint": 2, "evidence": 2},
    "command": {"project_build": 2541, "stars": 1695, "project": 2, "joint": 2},
}
STAGES = {"generation", "generation_repeat", "witness_prerequisites",
          "project_setup", "prerequisites_repeat", "audit_inputs",
          "project_build", "stars", "join", "project", "joint", "evidence"}


def timestamp(s):
    t = datetime.fromisoformat(s)
    require(t.tzinfo is not None, "Missing time zone")
    return t


def check_runs(info):
    require(set(info["executions"]) == set(info["artifacts"]) == set(EXECUTIONS),
            "Need both independent schedules")
    require(info["input_manifest"] == provenance.ARCHIVED_INPUTS, "Different snapshot")
    require(info["command"]["jobs"] > 0 and info["command"]["threads"] > 0
            and info["command"]["packages"] == "pinned_external_checkouts", "Invalid replay options")
    require("4.36.0-rc1" in info["software"]["lean"], "Unexpected Lean release")
    sizes = info["disk_KiB"]
    require(set(sizes) == {"external_packages", "project_build", "certificate_build",
                           "audit_evidence", "whole_workspace"}
            and all(type(n) is int and 0 < n <= sizes["whole_workspace"] for n in sizes.values()),
            "Incomplete disk usage record")
    for schedule, steps in info["executions"].items():
        windows = {}
        for step in steps:
            start, end = (timestamp(step[k]) for k in ("start", "finish"))
            require(step["stage"] not in windows and step["exit_code"] == 0 and
                    (end - start).total_seconds() == step["seconds"] >= 0, "Invalid run result")
            windows[step["stage"]] = (start, end)
        one_command = schedule == "command"
        require(set(windows) == ({"replay.py"} if one_command else STAGES), "Missing run stage")
        # A background process may have been waiting for prerequisites. Its
        # launch time alone gives no evidence that two compilations overlapped.
        out = info["artifacts"][schedule]
        require(set(out) == set(ARTIFACTS[schedule]), "Incomplete artifact record")
        first, last = {}, {}
        for key, item in out.items():
            lo, hi = windows["replay.py" if one_command else key]
            first[key], last[key] = timestamp(item["first"]), timestamp(item["last"])
            require(item["files"] == ARTIFACTS[schedule][key]
                    and lo <= first[key] <= last[key] <= hi, f"Invalid artifacts for {key}")
        require(last["project_build"] <= first["project"] and last["stars"] <= first["joint"],
                "Audit before object creation")
        if one_command:
            require(last["project"] <= first["stars"], "Incorrect replay order")
        else:
            require(last["prerequisites_repeat"] <= first["project_build"] and
                    max(first["project_build"], first["stars"]) < min(last["project_build"], last["stars"]),
                    "Missing compilation overlap")
            require(max(windows[k][1] for k in ("project_build", "stars", "generation_repeat"))
                    <= first["join"] and windows["join"][1] <= first["joint"]
                    and max(windows[k][1] for k in ("joint", "project")) <= first["evidence"],
                    "Invalid join or final evidence order")


def check_parameter_log(raw):
    """Reject extra lines, including any truncated repeat after the summary."""
    lines = raw.splitlines()
    require(len(lines) == 106 and lines[-1] == "Checked 105 distinct checkerboard paper instances",
            "Unexpected parameter log length or ending")
    require(all(line.startswith("PEPSProofs.ReadoutBorn.ParameterAudit.case_") for line in lines[:-1]),
            "Malformed parameter record")
    paper.read_parameters(raw)


def supporting_files():
    return {"refinements/" + name for name in (*refinements.FILES, "run.json")}


def check_support_run(stamp, data, runs, schedule):
    record = json.loads(read(stamp))
    start, end = (timestamp(record[k]) for k in ("start", "finish"))
    prior = max(timestamp(step["finish"]) for step in runs["executions"][schedule])
    require(prior <= start <= end, "Supporting results precede the completed core replay")
    require(record == {"start": record["start"], "finish": record["finish"],
                       "inputs_sha256": sha(data / "inputs.sha256"),
                       "objects_sha256": sha(data / "objects.sha256"),
                       "summary_sha256": sha(data / "summary.json")},
            "Different inputs or proof receipts in supporting run")


def check_extended_inventory(core, extended):
    """Check row-by-row preservation and the named theorem floor in each module."""
    def module_rows(text):
        lines = text.splitlines()
        require(lines and lines[-1].startswith("PEPS_TOTAL\t") and
                all(s.startswith("PEPS_MODULE\t") for s in lines[:-1]),
                "Inventory must end with exactly one total")
        return {s.split("\t")[1]: s for s in lines[:-1]}

    before, after = module_rows(core), module_rows(extended)
    require(not set(refinements.MODULES).intersection(before), "Support module in core inventory")
    audit.validate_inventory(core, before)
    audit.validate_inventory(extended, set(before).union(refinements.MODULES))
    require(all(after[name] == row for name, row in before.items()),
            "Different core declaration counts")
    owners = list(refinements.names().values())
    for stem in refinements.MODULES:
        require(int(after[stem].split("\t")[3]) >= owners.count(stem),
                "Fewer theorems than named results in " + stem)


def supporting_summary(folder):
    data = folder / "refinements"
    counts = refinements.validate(data, folder)
    check_extended_inventory(read(folder / "joint/inventory.tsv"), read(data / "inventory.tsv"))
    return counts


def check_support(folder, info):
    data = folder / "refinements"
    counts = supporting_summary(folder)
    for schedule in EXECUTIONS:
        stamp = Path("refinements/run.json")
        if schedule == "coordinated":
            stamp = Path("coordinated") / stamp
        check_support_run(folder / stamp, data, info, schedule)
    return counts


def compare_files(base, other, hashes):
    """Every proof, dependency and object receipt must agree. Timings may vary."""
    changed = {name for name, h in hashes.items() if sha(base / name) != h}
    for name in changed:
        if name == "refinements/run.json":
            # Each run has its own timestamps, checked against its own core build.
            continue
        require(name in {"project/tests/project.log", "project/tests/release.log"},
                "Independent proof receipts differ in " + name)
        def stable(folder):
            return re.sub(r"^(Ran [0-9]+ tests in )([0-9.]+)s$", r"\1<time>s",
                          read(folder / name), flags=re.M)
        require(stable(base) == stable(other), "Test logs differ beyond timing")
    return changed


def distinct_runs(changed):
    require("refinements/run.json" in changed, "Expected two independent supporting run records")


def combine(command, coordinated, run_file, out, generated):
    """Keep complete evidence from both executions, storing identical bytes once."""
    base = evidence_files() | supporting_files()
    exact_files(command, base)
    exact_files(coordinated, base | {"summary.json", "shared-base.sha256"})
    info = json.loads(read(run_file))
    check_runs(info)
    for d, schedule in ((command, "command"), (coordinated, "coordinated")):
        data = d / "refinements"
        supporting_summary(d)
        check_support_run(data / "run.json", data, info, schedule)
        summary = verify.verify_evidence(d, generated / "lean", generated / "stars", archived=True)
        require(summary == json.loads(read(coordinated / "summary.json")), "Different audit summaries")
    results = {name: sha(coordinated / name) for name in base}
    different = compare_files(command, coordinated, results)
    distinct_runs(different)
    items = {name: command / name for name in base}
    items.update({"coordinated/" + name: coordinated / name for name in different})
    for name in ("summary.json", "shared-base.sha256"):
        items[name] = coordinated / name
    items["runs.json"] = run_file
    out.mkdir()
    copy_files(items, out)
    write_hashes(out / "coordinated.sha256", results)


def check_evidence(folder, generated):
    base = evidence_files() | supporting_files()
    hashes = read_hashes(folder / "coordinated.sha256")
    require(set(hashes) == base, "Missing second-run evidence")
    changed = compare_files(folder, folder / "coordinated", hashes)
    distinct_runs(changed)
    exact_files(folder, base | {"coordinated.sha256", "summary.json", "shared-base.sha256", "runs.json"}
                | {"coordinated/" + name for name in changed})
    for name in changed:
        require(sha(folder / "coordinated" / name) == hashes[name], "Wrong second-run receipt")
    check_shared(folder)
    check_parameter_log(read(folder / "joint/paper/Parameter105.log"))
    info = json.loads(read(folder / "runs.json"))
    check_runs(info)
    require(info["software"]["lean"] == read(folder / "project/lean-version.txt").strip(),
            "Lean version differs between records")
    summary = verify.verify_evidence(folder, generated / "lean", generated / "stars", archived=True)
    require(summary == json.loads(read(folder / "summary.json")) and
            all(summary[k] == v for k, v in SUMMARY.items()), "Audit summary mismatch")
    return {**summary, "extended": check_support(folder, info)}


def front_zh(summary, runs):
    extended = summary["extended"]
    return f"""# PEPSProofs v{VERSION} 核验导航

[English](README.md) · [中英文交互依赖图](DEPENDENCIES.html) · [中文 SVG](DEPENDENCIES-zh.svg) · [14 条证明路径](PROOF_PATHS.md)

本包对应 Song Cheng 的 *Bath-induced locality in random projected entangled pair states*，
以 2026 年 12 月 10 日稿为准。[定理索引](lean/theorem_index.tsv)保留标签和行号，发行包不含论文原文。

**正文 14/14 条定理。** 分母只计补充材料之前的 `theorem` 环境。
[逐条核对表](lean/MAIN_THEOREMS.md)列明量词、假设、概率事件、成本和证明路线。
论文陈述与 Lean 命题的对应由人工核对。Lean 内核检查形式命题的证明。
附录不在本版的覆盖率统计中。

## 如何查一条定理

解压后，用浏览器打开[中文 SVG](DEPENDENCIES-zh.svg)。上半部列出正文 14 条定理的 66 个入口，
下半部列出 7 个文件的 60 条辅助结论。每行的深色格对应右侧示例。
点击任一格即可跳到离线交互图中对应的 Lean 声明。

1. 如果直接打开[交互图](DEPENDENCIES.html)，先按标签选择定理，再选择一个 Lean 入口。
   展开源码位置和 Lean 陈述即可核对入口。网页在离线状态下也能使用。
2. 展开直接引用，或输入模块名查一条最短引用路径。路径沿命题类型和证明项中的引用追踪，
   导入模块本身不构成使用证据。图中展示的路径不一定唯一。
3. 用[入口索引](ENTRY_POINTS.tsv)定位 Lean 源码，对照[公理清单](evidence/joint/paper/theorems.tsv)。
   点击“查看辅助结论”可以查分组、采样、算术等结果的原始证明代码和引用路径。
   也可直接查看[辅助结论源码位置](SUPPORTING.tsv)、[公理](evidence/refinements/theorems.tsv)和[引用路径](evidence/refinements/paths.tsv)。

## 阅读结论时需保留的条件

- [`thm:A`](lean/PEPSProofs/TorusNativeTheorem.lean#L130) 保留实际前缀局部性假设。
  [D = 5 全环面定理](lean/PEPSProofs/FiveFullTorusTheorem.lean#L29)在原始高斯分布下关闭了中间的局部估计假设。
- [棋盘采样](lean/StarCertificate/ThroughSeven.lean#L35)量化所有整数 $D\\ge6, p\\ge2$。
  [105 组参数](evidence/joint/paper/parameters.tsv)逐组检查这个一般结论的特例。
- [分组符号界](lean/PEPSProofs/GaugeGroupingSignTheorem.lean)要求增长预算下的指数最终为正。
  [最优独立配对采样](lean/PEPSProofs/GaugeGroupingSamplingCertificate.lean)有成功概率上界。
  自适应满支撑提议对应相对均方误差下界。
- [算术指令表](lean/release/refinements/Registers.lean)把所有张量输入上共用的电路和返回计数相连。
  每次运行计入实际的标量运算与比较。查找历史、按规定截断记录和产生外部均匀随机数不计费。
  此处不主张比特复杂度或所有历史指令表的总大小上界。
- [稀疏采样](lean/release/refinements/SparseRates.lean)还覆盖实数间距、比较区间的右端点、
  边长 1 和 2 的环面以及空测量集。

## 如何复验

先在压缩包所在目录对照可信来源的校验值。Linux 可运行
`sha256sum -c PEPSProofs-v{VERSION}.zip.sha256`，macOS 可运行
`shasum -a 256 -c PEPSProofs-v{VERSION}.zip.sha256`。随后解压到新目录。
进入含 `SHA256SUMS` 的根目录，保持内容不变，运行离线核对。

```sh
python3 -B lean/release/package.py check
```

离线核对使用保存的 Lean 日志。要让 Lean 重新检查证明，请先读[复验指南](lean/release/README.md)。
在同一个解压目录中依次执行下列命令。构建目标必须是尚不存在的新目录。

```sh
python3 -B lean/release/replay.py ../PEPSProofs-fresh --jobs 4 --threads 8
python3 -B lean/release/refinements.py ../PEPSProofs-fresh
```

[两轮记录](evidence/runs.json)包含软件版本、构建时段和磁盘用量。
记录中的顺序复验使用了 {runs["command"]["threads"]} 个 Lake 线程、至多 {runs["command"]["jobs"]} 个并行证书进程。
两轮均从空的项目构建目录开始，复用锁定版本的第三方依赖。
核心清点覆盖 4,236 个模块。扩展清点含核心和另外 8 个模块，
共 {extended["declarations"]:,} 个声明，其中 {extended["theorems"]:,} 条定理声明。
审计只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集，同时扫描证明占位符。

项目代码和生成脚本采用 [Apache-2.0](LICENSE)。手稿和第三方软件的权利说明见
[许可与依赖](lean/THIRD_PARTY.md)。
"""


def front_page(summary, runs):
    n = summary["theorems"]
    private = summary["private_theorems"]
    declarations = summary["declarations"]
    return f"""# PEPSProofs v{VERSION}

[中文核验导航](README.zh-CN.md)

Lean 4 proofs for Song Cheng's *Bath-induced locality in random projected entangled pair states*
(10 December 2026). The [index](lean/theorem_index.tsv) gives labels and line numbers.
The reference text is separate from the proof package.

**14 of 14 main-text theorem labels.** Start with the [statement review](lean/MAIN_THEOREMS.md).
It lists hypotheses, parameter ranges, error events, operation counts and differences in proof strategy.
The first theorem assumes actual-prefix locality. This release makes no claim of complete appendix coverage.

[Interactive dependency map](DEPENDENCIES.html) · [English SVG](DEPENDENCIES.svg) ·
[中文 SVG](DEPENDENCIES-zh.svg) · [14 proof paths](PROOF_PATHS.md) ·
[Main entry points](ENTRY_POINTS.tsv) · [Supporting results](SUPPORTING.tsv) · [Lean statements](evidence/joint/paper/statements.md)

Both printable SVGs show 66 entries for the 14 main theorems and 60 supporting results
from seven files. The dark mark in each row identifies the example shown. After extracting
the package, open either SVG in a browser and click a mark to see that entry in the offline map.

## Check the package

Run these commands from the unmodified extracted directory. The first command verifies the
archived files, proof records, two-run comparison and diagrams offline. The next two
rebuild the core in a **new sibling directory**, then compile and audit the supporting
proofs on those fresh objects. They require a Lean installation
and access to the locked dependencies. See the [reproduction guide](lean/release/README.md)
for the software, storage and parallelism needed for a full replay.

```sh
python3 -B lean/release/package.py check
python3 -B lean/release/replay.py ../PEPSProofs-fresh --jobs 4 --threads 8
python3 -B lean/release/refinements.py ../PEPSProofs-fresh
```

## Verification results

| Check | Result |
|---|---:|
| Main-text Lean entries, including supporting results and regression checks | 66 |
| Declaration inventory across 4,236 compiled modules | {declarations:,} |
| Theorem declarations in that inventory | {n:,} |
| Private theorems included in that count | {private:,} |
| Independent statement and behavior checks | 47 |
| Named results in the core release checks | 28 |
| Further results on sparse sampling and arithmetic programs | 32 |
| Extended inventory across 4,244 modules, including the core | {summary["extended"]["declarations"]:,} |
| Checkerboard audit programs | 358 |
| Additional checkerboard parameter specializations | 105 |

Each audited declaration uses a subset of `propext`, `Classical.choice` and `Quot.sound`.
The inventory uses Lean's transitive axiom lists. The source scan also rejects proof
placeholders. The correspondence between the paper and Lean is a mathematical review.

The [extended inventory](evidence/refinements/summary.json) includes the 4,236 core modules,
the regression checks and seven supporting proof files. The [60 supporting results](evidence/refinements/theorems.tsv)
have individual axiom lists and [dependency paths](evidence/refinements/paths.tsv).

Two clean project builds used the same pinned external dependency checkouts.
The recorded replay used {runs["command"]["threads"]} Lake threads and up to
{runs["command"]["jobs"]} simultaneous certificate checks.
The [run record](evidence/runs.json) lists the software and each stage's elapsed time
and exit status. See the [summary](evidence/summary.json), the [14-label index](evidence/joint/paper/labels.json)
and the [declaration counts by module](evidence/joint/inventory.tsv).

The project's code and certificate generators use the [Apache License 2.0](LICENSE).
See [licensing and dependencies](lean/THIRD_PARTY.md) for third-party notices.
"""


def check_links(root):
    targets = ["README.md", "PROOF_PATHS.md", "lean/release/README.md",
               "lean/MAIN_THEOREMS.md", "lean/THIRD_PARTY.md"]
    if (root / "README.zh-CN.md").is_file():
        targets.append("README.zh-CN.md")
    for name in targets:
        f = root / name
        for link in re.findall(r"\[[^\]\n]+\]\(([^)\n]+)\)", read(f)):
            if link.startswith("https://"):
                continue
            rel, _, fragment = link.partition("#")
            path = (f.parent / rel).resolve()
            require(root in path.parents and path.is_file(), f"Missing local link in {name}: {link}")
            if fragment:
                m = re.fullmatch(r"L([0-9]+)(?:-L([0-9]+))?", fragment)
                require(m and 1 <= int(m[1]) <= int(m[2] or m[1]) <= len(read(path).splitlines()),
                        f"Invalid line reference in {name}: {link}")


def public_tree(root, summary):
    """Regenerate every presentation file in a separate folder for comparison."""
    runs = json.loads(read(root / "evidence/runs.json"))
    require(read(root / "README.md") == front_page(summary, runs), "Different front page")
    require(read(root / "README.zh-CN.md") == front_zh(summary, runs), "Different Chinese front page")
    check_links(root)
    with tempfile.TemporaryDirectory() as scratch:
        diagram.write(root / "evidence", Path(scratch))
        for name in MAPS:
            require(sha(root / name) == sha(Path(scratch) / name), f"Unverified diagram {name}")


def check():
    total = verify.verify_tree(ROOT)
    src = source_files()
    gen = generated_files(ROOT / "generated")
    expected = set(src) | {"generated/" + name for name in gen}
    expected |= {"evidence/" + name for name in verify.regular_files(ROOT / "evidence")}
    exact_files(ROOT, expected | {"LICENSE", "README.md", "README.zh-CN.md", "SHA256SUMS", *MAPS})
    summary = check_evidence(ROOT / "evidence", ROOT / "generated")
    public_tree(ROOT, summary)
    print(json.dumps(summary, sort_keys=True, indent=2))
    print(f"Verified {total} hashes, both archived runs, local links, three maps and 14 paths.")
    print("Offline check complete. For a fresh check run replay.py followed by refinements.py.")


def make_tree(out, evidence, generated):
    """Build exclusively from checked inputs, with no reference to a .lake folder."""
    summary = check_evidence(evidence, generated)
    src = source_files()
    src.update({"generated/" + k: v for k, v in generated_files(generated).items()})
    src.update({"evidence/" + k: evidence / k for k in verify.regular_files(evidence)})
    src["LICENSE"] = LEAN / "LICENSE"
    out.mkdir()
    copy_files(src, out)
    runs = json.loads(read(out / "evidence/runs.json"))
    (out / "README.md").write_bytes(front_page(summary, runs).encode("utf-8"))
    (out / "README.zh-CN.md").write_bytes(front_zh(summary, runs).encode("utf-8"))
    diagram.write(out / "evidence", out)
    listed = {name: sha(out / name) for name in verify.regular_files(out)}
    write_hashes(out / "SHA256SUMS", listed)
    subprocess.run([sys.executable, "-B", "lean/release/package.py", "check"], check=True, cwd=out)


def write_zip(root, dest):
    """Sorted files with fixed timestamps, mode bits and a single archive root."""
    stamp = diagram.MAP_DATE.timetuple()[:6]
    with zipfile.ZipFile(dest, "x", compression=zipfile.ZIP_DEFLATED) as handle:
        for name in sorted(verify.regular_files(root)):
            item = zipfile.ZipInfo(NAME + "/" + name, date_time=stamp)
            item.compress_type = zipfile.ZIP_DEFLATED
            item.create_system = 3
            item.external_attr = (stat.S_IFREG | 0o644) << 16
            with handle.open(item, "w") as zf, (root / name).open("rb") as src:
                shutil.copyfileobj(src, zf, 1024 * 1024)
    with zipfile.ZipFile(dest) as handle:
        require(handle.testzip() is None, "ZIP CRC check failed")


def pack(destination, evidence, generated):
    destination.mkdir()
    with tempfile.TemporaryDirectory(dir=destination) as tmp:
        work = Path(tmp)
        folder, archive = work / NAME, work / (NAME + ".zip")
        make_tree(folder, evidence, generated)
        write_zip(folder, archive)
        h = sha(archive)
        folder.rename(destination / NAME)
        archive.rename(destination / archive.name)
        write_hashes(destination / (archive.name + ".sha256"), {archive.name: h})
        print(f"{h}  {archive.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(required=True, dest="action")
    actions.add_parser("check", help="check a full Git checkout or the extracted package offline")
    build = actions.add_parser("pack", help="recreate the ZIP and folder in a new directory")
    build.add_argument("destination", type=Path)
    build.add_argument("--evidence", type=Path, default=ROOT / "evidence")
    build.add_argument("--generated", type=Path, default=ROOT / "generated")
    merge = actions.add_parser("combine", help="join evidence from the two publication runs")
    for key in ("command", "coordinated", "run_file", "destination", "generated"):
        merge.add_argument(key, type=Path)
    args = parser.parse_args()
    if args.action == "check":
        # A checkout has Git metadata and a source manifest. The ZIP has an
        # exhaustive manifest and must pass the strict extraction check.
        if (ROOT / ".git").is_dir() and (ROOT / "verify.py").is_file():
            require((ROOT / "generated").is_dir(),
                    "A full check requires generated/. Use verify.py for a source-only checkout.")
            subprocess.run([sys.executable, "-B", "verify.py"], cwd=ROOT, check=True)
        else:
            check()
    elif args.action == "pack":
        pack(args.destination.resolve(), args.evidence.resolve(), args.generated.resolve())
    else:
        combine(args.command.resolve(), args.coordinated.resolve(), args.run_file.resolve(),
                args.destination.resolve(), args.generated.resolve())


if __name__ == "__main__":
    main()
