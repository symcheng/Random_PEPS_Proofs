# Random PEPS Proofs

**Lean 4 · v1.0** · [English](README.md) · [逐条核对表](lean/MAIN_THEOREMS.md) · [证明路径](PROOF_PATHS.md) · [中文依赖图](DEPENDENCIES-zh.svg)

本项目收录 Song Cheng 的论文 *Bath-induced locality in random projected entangled pair states*（2026 年 12 月 10 日稿）所涉及的 Lean 证明。论文研究随机投影纠缠对态（PEPS）的经典模拟、采样和符号问题。

[逐条核对表](lean/MAIN_THEOREMS.md)覆盖**正文的全部 14 个定理标签**。论文陈述与形式命题之间的对应由数学审阅确认，Lean 内核检查形式命题的证明。补充材料不计入这 14 条。

本项目不附论文原文。[定理索引](lean/theorem_index.tsv)只保留标签和参考行号。复验无需论文文件。

## 从定理找到证明

| 结论和条件 | 标签与核对说明 | Lean 入口 |
| --- | --- | --- |
| D、p 均至少为 2 时，在实际前缀局部性假设下按相对误差近似计算范数平方 | [`thm:A`](lean/MAIN_THEOREMS.md#1-actual-prefix-locality-implies-efficient-norm-approximation) | [`thmA`](lean/PEPSProofs/TorusNativeTheorem.lean#L130) |
| D = 5、p ≥ 2、L ≥ 3 的全环面定理，所需局部估计已在高斯分布下证明 | [`fd:thm:fivefull`](lean/MAIN_THEOREMS.md#3-full-torus-at-bond-dimension-five) | [`fiveFullTorus`](lean/PEPSProofs/FiveFullTorusTheorem.lean#L86) |
| D ≥ 6、p ≥ 2、偶数 L ≥ 4 时，在棋盘格的一种颜色上做联合 Born 采样 | [`ext:thm:checkerboardsixqubits`](lean/MAIN_THEOREMS.md#8-fixed-and-adaptive-checkerboard-sampling) | [`checkerboard_joint_paper`](lean/StarCertificate/ThroughSeven.lean#L35) |

棋盘格采样协议须在抽取高斯张量前选定，执行时可以根据此前的测量结果自适应调整。全称证明覆盖上表给出的整个参数范围，[105 组具体参数](evidence/joint/paper/parameters.tsv)是另做的特例检查。

[66 个正文入口](ENTRY_POINTS.tsv)包括辅助命题和回归检查。另有 [60 条单独审计的辅助结论](SUPPORTING.tsv)。

把仓库下载到本地，用浏览器打开 [DEPENDENCIES.html](DEPENDENCIES.html)，就能离线查看源码位置、Lean 陈述和引用路径。要查看 D = 5 的证明如何用到局部估计，可在仓库根目录运行

```sh
python3 -B lean/release/routes.py fd:thm:fivefull FrontierGaussianLocalBounds
```

## 离线核对已有记录

在 Linux 或 macOS 上，进入仓库根目录运行以下命令。只需 Python 3.9 或更高版本和标准库。Windows 用户可在 WSL 中使用 LF 换行的副本。

```sh
python3 -B verify.py
```

这一步检查[源码及审计文件的哈希](SHA256SUMS)，比对[两轮构建记录](evidence/runs.json)，重新生成依赖图和索引。[正文入口](evidence/joint/paper/theorems.tsv)与[辅助结论](evidence/refinements/theorems.tsv)的公理清单仅用到 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。审计也扫描了证明占位符。

完整副本中的 `generated/` 与 `lean/`、`evidence/` 并列。只要有这个目录，以上命令还会核对其中全部 2,170 个生成文件。Git 跟踪源码、生成脚本和审计记录，生成文件随 **PEPSProofs-v1.0.zip** 提供。

若 ZIP 在仓库根目录，下面的命令会在临时目录内解压并核对它。

```sh
python3 -B verify.py --archive PEPSProofs-v1.0.zip
```

[ZIP 校验值](PEPSProofs-v1.0.zip.sha256)只适用于上述完整发行包。GitHub 自动生成的源码包只含 Git 中的文件。两种离线检查都读取已保存的 Lean 输出。两轮原始审计使用论文文件提取标签，公开版改用索引，Lean 源码和原始审计记录保持不变。

## 用 Lean 从头复验

在 Linux 服务器上，从仓库根目录依次运行以下两条命令。第一步新建与仓库同级的目录，重新生成数值证书并构建核心证明。第二步用刚构建的结果复核辅助证明。

```sh
python3 -B lean/release/replay.py ../PEPSProofs-fresh --jobs 4 --threads 8
python3 -B lean/release/refinements.py ../PEPSProofs-fresh
```

每次复验都要指定尚不存在的目标目录。完整计算需要较多资源，环境要求和用量见[复验指南](lean/release/README.md#2-rebuild-the-entire-proof)。[工具链](lean/lean-toolchain)固定 Lean 4.36.0-rc1，[Lake 清单](lean/lake-manifest.json)固定 mathlib、TNLean 和其余依赖版本。

## 引用与许可

引用软件时请注明[版本信息](CITATION.cff)。项目代码和证书生成器采用 [Apache-2.0](LICENSE)。手稿和第三方项目[保留各自的权利与许可](lean/THIRD_PARTY.md)。
