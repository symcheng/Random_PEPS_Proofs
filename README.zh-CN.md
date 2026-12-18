# 随机 PEPS 的 Lean 证明

**v1.1 · Lean 4** · [English](README.md) · [逐条核对表](lean/MAIN_THEOREMS.md) · [中文依赖图](DEPENDENCIES-zh.svg) · [审计记录](evidence/README.md)

本包收录 Song Cheng 的论文 *Bath-induced locality in random projected entangled pair states: classical simulability, sampling, and the sign problem* 的形式化证明。

**旗舰稿正文 15/15 条定理全部通过 Lean 验证**，无 `sorry`。分母只计算补充材料之前的定理环境。[正文索引](lean/flagship/theorem_index.tsv)给出标签和原文行号，[逐条核对表](lean/MAIN_THEOREMS.md)说明原文的假设、量词和结论如何对应 Lean 陈述。论文文件单独保留，复验可独立完成。

## v1.1 的两处变化

| 定理 | 范围和结论 | Lean 入口 |
| --- | --- | --- |
| **04** · [三组低维参数](lean/MAIN_THEOREMS.md#4-three-low-dimensional-cases) | 按键维、物理维的顺序为 $(D,p)=(3,2),(4,2),(2,3)$。对任意边长 $L\ge3$ 的正方形环面，给出响应上界、范数平方和四项局域量的估计。 | [`lowCorner`](lean/flagship/FlagshipPaper.lean#L121) |
| **06** · [四项联合估计](lean/MAIN_THEOREMS.md#6-four-simultaneous-local-outputs) | 覆盖 $p,D\ge2$ 且 $(p,D)\ne(2,2)$ 的全部情形。给定查询后，四项估计在同一个可测成功事件上成立。 | [`fullObservables`](lean/flagship/FlagshipPaper.lean#L93) |

[两条证明的导读](lean/flagship/README.md)给出了从定理到高斯估计和 665 次精确比较的路径。[算术模型](lean/MAIN_THEOREMS.md#arithmetic-model-and-exclusions)计算非一致算术电路的执行代价，范围不含电路生成、比特复杂度和数值稳定性。

## 怎么看依赖图

下载后，在浏览器里打开 [DEPENDENCIES.html](DEPENDENCIES.html)。页面可离线切换中英文，查看 Lean 打印的陈述、公理、直接引用和通向数值证书的路径。[中文 SVG](DEPENDENCIES-zh.svg) 和[英文 SVG](DEPENDENCIES.svg) 与 HTML 放在同一目录时，可以点击每个标记跳到相应证明。也可以直接在 GitHub 上查看 [15 条示例路径](PROOF_PATHS.md)，逐步进入源码。

[67 个正文入口](ENTRY_POINTS.tsv)包含定理分项和回归检查，[60 条辅助结论](SUPPORTING.tsv)单独核验。例如，[定理 1](lean/MAIN_THEOREMS.md#1-actual-prefix-locality-implies-efficient-norm-approximation)以实际前缀局部性为假设，[定理 3](lean/MAIN_THEOREMS.md#3-full-torus-at-bond-dimension-five)在 $D=5$ 时从高斯模型证明所需的局部估计。

[联合审计](evidence/summary.json)检查了 4,303 个项目模块和 1,019,521 个声明，其中包括 614,362 条 Lean 定理。审计拒绝项目自设公理，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。[105 组棋盘格参数](evidence/joint/paper/parameters.tsv)是对[全参数定理](lean/StarCertificate/ThroughSeven.lean#L35)的额外实例检查。

## 离线检查证据

在项目根目录运行以下命令，只需 Python 3.9 或更高版本的标准库。

```sh
python3 -B verify.py
```

程序核对文件摘要、还原审计日志，并重新生成图表和索引。Git 仓库包含源码、生成器和证据。**PEPSProofs-v1.1.zip** 另含 2,170 个生成文件，解压后使用同一命令即可核对。要直接比较 ZIP 与 Git 仓库，可把 ZIP 放在仓库根目录再运行

```sh
python3 -B verify.py --archive PEPSProofs-v1.1.zip
```

## 重新运行 Lean

在 Linux 服务器上指定一个尚不存在的目录。[复验指南](lean/release/README.md)说明了运行环境、资源需求和复用已核验基础对象的方法。[工具链](lean/lean-toolchain)固定为 Lean 4.36.0-rc1，[Lake 依赖清单](lean/lake-manifest.json)锁定 mathlib、TNLean 等库的版本。

```sh
python3 -B lean/flagship/rebuild.py ../PEPSProofs-fresh --jobs 4 --threads 8
```

[版本变化](CHANGELOG.md) · [引用信息](CITATION.cff) · [Apache-2.0 许可](LICENSE) · [第三方声明和论文权利](lean/THIRD_PARTY.md)
