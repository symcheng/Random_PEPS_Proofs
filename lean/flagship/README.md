# Tracing the two v1.1 proofs

The [statement review](../MAIN_THEOREMS.md) covers all 15 main-text theorems.
This guide follows the two entries that changed in v1.1. Both concern a
square torus of side $L \ge 3$ with independent standard complex Gaussian
tensor entries. Write $D$ for the bond dimension and $p$ for the physical
dimension.

| Label | Lean theorem in `PEPSProofs.Flagship.Paper` | Scope |
|---|---|---|
| `fd:thm:lowcorner` | [`lowCorner`](FlagshipPaper.lean#L121) | Response bounds, squared norm and four local outputs for $(D,p)=(3,2),(4,2),(2,3)$ |
| `ext:thm:fullobservables` | [`fullObservables`](FlagshipPaper.lean#L93) | Four local outputs for all $p,D\ge 2$ except $(2,2)$ |

The first theorem takes arguments in **bond, physical** order. The second
takes **physical, bond**. The [dimension split](../PEPSProofs/LowCornerAlgorithms.lean#L85)
proves that the three pairs complete the [earlier range](../PEPSProofs/FullObservables.lean#L18).

## What the bounds say

Fix a retained set $U$ and distinct sites $v,w$ outside it. Let $d$ be
their graph distance and $R=(49/50)^{d/2}$. All four contractions in the
[cross-ratio](../PEPSProofs/FiveFullReadout.lean#L16)
$Q=F(Uvw)F(U)/(F(Uv)F(Uw))$ use the same Gaussian sample. Here $Uv$
means $U\cup\{v\}$, and similarly for $Uw$ and $Uvw$.
For the three pairs, [`Response`](../PEPSProofs/LowCornerReadout.lean#L94)
proves integrability and bounds both $\mathbb E|Q-1|$ and
$\mathbb E|\log Q|$ by $200R$. Adding $w$ to $U$ changes the normalized
cavity at $v$ by at most $100R$ in mean [trace norm](../PEPSProofs/TorusGaussianPrefix.lean#L21).

Fix $0<\epsilon,\eta<1$. For the three pairs,
[`NormApproximation`](FlagshipPaper.lean#L30) gives a deterministic estimate
of the squared norm with relative error at most $\epsilon$ on a measurable
event of probability at least $1-\eta$.

For any pair covered by `fullObservables`,
[`ObservableApproximation`](FlagshipPaper.lean#L64) gives a separate
deterministic evaluator for each fixed query. Choose a support bound
$m\ge 1$ and a set $X$ of at most $m$ sites. Specify a unit vector
at each site of $X$ for a product projection, a Hermitian observable
$O$ on $X$ and two Hermitian contractions at any distinct sites. Fix these
data before the draw. **One measurable event** of probability at least $1-\eta$ covers all four estimates.

| Output | Error bound |
|---|---|
| Born probability and projected squared norm | Relative error $\epsilon$ for each |
| Normalized expectation of $O$ | Additive error $\epsilon\lVert O\rVert$ |
| Connected correlation at arbitrary separation | Additive error $\epsilon$ |

Each [circuit evaluator](../PEPSProofs/LowCornerAlgorithms.lean#L17) uses
at most $K(L^2/(\epsilon\eta))^a$ arithmetic operations on **every input**,
including draws outside the success event. The [cost proofs](FlagshipResults.lean)
use [polynomial bounds](../release/CostBounds.lean#L91) with $K$ and the
natural degree $a$ fixed by $D,p$ and, for observables, $m$. The
[nonuniform arithmetic model](../MAIN_THEOREMS.md#arithmetic-model-and-exclusions)
excludes circuit synthesis, bit complexity and numerical stability.

## How the proofs fit together

Arrows point from a conclusion to the ingredients it uses.

```mermaid
flowchart TD
  L["lowCorner"] --> R["Response and squared norm"]
  L --> O["fullObservables"]
  O --> S["Dimension split"]
  S --> E["Earlier exterior decay"]
  S --> D["Decay for the three pairs"]
  R --> D
  R --> C["Circuit and cost proofs"]
  O --> C
  D --> A["Gaussian deletion bound"]
  D --> I["Distance induction"]
  A --> H["Endpoint derivatives, Haar rotations and resampling"]
  I --> T["Torus geometry and rational comparisons"]
```

1. [`endpoint_secant`](../PEPSProofs/LowCornerEndpoint.lean#L24) bounds the
   squared difference of two normalized states by the mean of the squared
   endpoint derivatives. Each derivative is a positive multiple of the
   difference, and the two multipliers are reciprocals.
2. Expanding [the square](../PEPSProofs/LowCornerEndpoint.lean#L41) gives
   two squares and a signed mixed term. [`row_bounds`](../PEPSProofs/LowCornerRows.lean#L154)
   and [`mixed_haar_inverse`](../PEPSProofs/LowCornerMixed.lean#L53) control
   these terms. [`charge_weighted`](../PEPSProofs/LowCornerPurityCharge.lean#L36)
   keeps each endpoint's purity weight through the Haar average.
   [`error_resampling`](../PEPSProofs/LowCornerResample.lean#L71) identifies
   the resulting integral with the error under the original Gaussian law.
3. [`active_contact`](../PEPSProofs/LowCornerContact.lean#L98) bounds the
   effect of deleting an active site. [`sector_of_contact`](../PEPSProofs/LowCornerStepSector.lean#L56)
   removes common inactive sites and applies the [distance induction](../PEPSProofs/LowCornerStep.lean#L54).
   If [every selected endpoint](../PEPSProofs/FrontierInduction.lean#L135)
   is at least $t$ edges from $w$, the
   [mean squared projection error](../PEPSProofs/LowCornerStep.lean#L90) is at most
   $15(49/50)^t$.
4. [`sectors`](../PEPSProofs/LowCornerTheorem.lean#L12) supplies this bound
   for the Gaussian tensors. [`exterior`](../PEPSProofs/LowCornerReadout.lean#L86)
   converts it to decay with prefactor $(D+1)^{2m}\sqrt{15}$ and exponent
   $-\log(49/50)/2$. The [single-site estimate](../PEPSProofs/LowCornerReadout.lean#L23)
   gives the constant 100. [`probe_max`](../PEPSProofs/LowCornerReadout.lean#L44)
   costs a factor $p/(p-1)\le 2$, giving 200.

## Why 665 comparisons suffice

On a nonempty frontier the induction selects a site of maximal
[grade](../PEPSProofs/LowCornerGeometry.lean#L30). If the site has no fresh
neighbors, the [detached step](../PEPSProofs/LowCornerStep.lean#L40) applies.
With a fresh neighbor, the selected site has grade 0, 1, 2 or 3. The
[torus geometry](../PEPSProofs/LowCornerGeometryTorus.lean#L30) ensures
that the [codes of its exposed legs](../PEPSProofs/LowCornerGeometry.lean#L198)
form an admissible multiset. [`price_sum`](../PEPSProofs/LowCornerStepPrice.lean#L32)
preserves the multiplicities of the choices of neighboring sites.

For each admissible multiset, [`checkAt`](../PEPSProofs/LowCornerTableTypes.lean#L225)
makes one comparison per multiset of remote spectator grades below a
[size cutoff](../PEPSProofs/LowCornerTableTypes.lean#L170). A single tail
comparison covers every size at or above the cutoff.
[`envelope`](../PEPSProofs/LowCornerTableLemmas.lean#L108) proves this by
factoring out the product of the remote weights. Thus the same table
works for every $L$.

[`checkGrade_eq`](../PEPSProofs/LowCornerTableCheck.lean#L9) uses
`decide +kernel` to verify the [rational inequalities](../PEPSProofs/LowCornerTableTypes.lean#L215).
Each check verifies the sign of the slack before squaring to eliminate
a square root. [`contact_real`](../PEPSProofs/LowCornerStepPrice.lean#L100)
recovers the unsquared inequality and [`contact_step`](../PEPSProofs/LowCornerStepPrice.lean#L146)
applies it to the actual neighborhood.

[An independent count](CountComparisons.lean#L15) gives **509** comparisons
for $(3,2)$ and **78** each for $(4,2)$ and $(2,3)$, or **665** in total.
The [axiom lists](../../evidence/CountComparisons.log) cover both the count
and the inequalities.
The [105 checkerboard cases](../../evidence/joint/paper/parameters.tsv)
are separate specializations of the [general checkerboard theorem](../StarCertificate/ThroughSeven.lean#L35).

## Find a certificate

Run all commands from the repository root. The first command checks the
archived evidence offline. Each `route` query prints a shortest chain of Lean
references for each matching entry and module. After `route`, give a theorem
label and a case-insensitive part of a module name.

```sh
python3 -B verify.py
python3 -B lean/flagship/replay.py route fd:thm:lowcorner LowCornerTableCheck
python3 -B lean/flagship/replay.py route ext:thm:fullobservables UniformFrontierActual
python3 -B lean/flagship/replay.py route ext:thm:checkerboardsixqubits SevenPolygonCertificate
```

The three queries reach [`checkGrade_eq`](../PEPSProofs/LowCornerTableCheck.lean#L9), the
[earlier exterior estimate](../PEPSProofs/UniformFrontierActual.lean#L106)
and the [$D=7$ polygon certificate](../PEPSProofs/CheckerboardSevenPolygonCertificate.lean#L80).
The [recorded paths](../../evidence/audit-delta.tsv) for both updated theorems
reach all 57 `LowCorner` modules. The [traversal](../release/Paths.lean)
follows constants in declaration types and bodies.

- [Coverage by label](../../evidence/coverage.tsv) groups [67 main entries](../../evidence/theorems.tsv).
  [`AuditAll.lean`](AuditAll.lean) checks these and [60 supporting theorems](../../evidence/refinements/theorems.tsv).
  The [inventory](../../evidence/summary.json) covers 4,303 project modules,
  including [59 additions](../../evidence/additional-modules.tsv).
  The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [`Report.lean`](Report.lean) prints [the types and axioms](../../evidence/Report.log)
  for all 127 entries. The [1,682 direct references](../../evidence/direct-uses.tsv)
  give each dependency's name, kind and owning project module.

To recheck the proofs in Lean on x86-64 Linux, follow the
[build guide](../release/README.md) and use a fresh destination outside
the checkout.

```sh
python3 -B lean/flagship/rebuild.py ../PEPSProofs-fresh --jobs 4 --threads 8
```

The archive contains no manuscript files. If you have the reference TeX,
you can compare its 15 main-text theorem environments with the
[normalized statement hashes](statements.sha256.tsv). The [line index](theorem_index.tsv)
locates each statement. Matching the mathematical text to the Lean type
requires human review.

```sh
python3 -B lean/flagship/replay.py compare /path/to/flagship.tex
```
