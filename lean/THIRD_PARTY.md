# Licensing and dependencies

The project’s own Lean sources, audit tools and certificate generators in this
proof package are distributed under the Apache License, Version 2.0.
See [LICENSE](LICENSE). This includes the project scripts distributed in
`notes/theory_2026-12-01`, `notes/theory_2026-12-02` and `notes/theory_2026-12-03`
as inputs to the numerical checks and certificate generators. The first two
directories contain only two integer tables and eleven check programs or
data files needed by the extra D=7 comparisons.

The reference manuscript is separate from this proof distribution. The
[flagship index](flagship/theorem_index.tsv) and the [archived core index](theorem_index.tsv)
contain labels and line numbers only.
The authors retain their rights in the manuscript.

## External software

The archive ships no dependency checkouts or compiled libraries. The external
projects retain their own copyright notices and licenses. Lake resolves them
from [lake-manifest.json](lake-manifest.json). The links below point to the
license text at the pinned revision.

| Package | Revision | Upstream license |
|---|---|---|
| TNLean | `d9dca2ed9ef2f1804fbd7eb192560d54fa144c2c` | [Apache-2.0](https://github.com/LionSR/TNLean/blob/d9dca2ed9ef2f1804fbd7eb192560d54fa144c2c/LICENSE) |
| mathlib | `625d8914199bc567cca9b91f90e8e5afafa5ae51` | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/625d8914199bc567cca9b91f90e8e5afafa5ae51/LICENSE) |
| qiclean | `75609ecbfc3bc5617cdaaafbb3520ca3512c6a9e` | [Apache-2.0](https://github.com/LionSR/QICLean/blob/75609ecbfc3bc5617cdaaafbb3520ca3512c6a9e/LICENSE) |
| cslib | `acab13b776722f5efa897c780d6fa1a3069d709e` | [Apache-2.0](https://github.com/leanprover/cslib/blob/acab13b776722f5efa897c780d6fa1a3069d709e/LICENSE) |
| Gametheory | `439aaeb9caa7a7f943f9e72afc77751cbc5b0098` | [MIT](https://github.com/LionSR/Brouwer/blob/439aaeb9caa7a7f943f9e72afc77751cbc5b0098/LICENSE) |
| checkdecls | `3d425859e73fcfbef85b9638c2a91708ef4a22d4` | [Apache-2.0](https://github.com/PatrickMassot/checkdecls/blob/3d425859e73fcfbef85b9638c2a91708ef4a22d4/LICENSE) |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/c2d7840c65673533e15b499f25beecdc6227f7d8/LICENSE) |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/9d39f9bb0c30aa2f6200808805ff16e6ce950890/LICENSE) |
| importGraph | `b3cc36c295aa5e3e3c0197b09a6556298e710447` | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/b3cc36c295aa5e3e3c0197b09a6556298e710447/LICENSE) |
| proofwidgets | `17137fad38a2cc782ff00b323a13c3a991d085ab` | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/17137fad38a2cc782ff00b323a13c3a991d085ab/LICENSE) |
| aesop | `cbdde3aa2665915fb286c48bcd4cdf885c629511` | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/cbdde3aa2665915fb286c48bcd4cdf885c629511/LICENSE) |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/6d26f8bb4b2bb78f929ad160feac508866821316/LICENSE) |
| batteries | `4453b52d2468f4c346a8711d728c0742e7483c9b` | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/4453b52d2468f4c346a8711d728c0742e7483c9b/LICENSE) |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` | [MIT](https://github.com/leanprover/lean4-cli/blob/34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49/LICENSE) |

The Lean toolchain is specified in [lean-toolchain](lean-toolchain).
A Python 3 interpreter, Git and a C++17 compiler are build tools supplied by
the person reproducing the proof. No binaries or data from those installations
are included in the release.
