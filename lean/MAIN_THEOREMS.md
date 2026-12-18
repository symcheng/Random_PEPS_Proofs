# Main-text statement review

This review covers the **15 main-text theorems** in the flagship manuscript
for v1.1. The [index](flagship/theorem_index.tsv) gives each label and the
inclusive line range of its theorem environment. The reference source has
SHA-256 `84d031bc6b46406a1e644f3370ef83f9b9d28ce49218118ede2aa2420534a4ea`.
The [individual hashes](flagship/statements.sha256.tsv) identify the normalized
statements. The manuscript and its supplement are outside this distribution.

Two entries changed since v1.0. Entry 4 covers three new dimension pairs.
Entry 6 extends the four-output guarantee to every $p,D\ge2$ except $(2,2)$.
The [v1.1 map](flagship/replay.py) links the labels to
[67 Lean declarations](../evidence/theorems.tsv), including checks
on the cost model. The [combined audit](flagship/AuditAll.lean) also checks
[60 supporting results](../evidence/refinements/theorems.tsv).
Lean verifies the formal propositions and their proofs. Matching those
propositions to the manuscript requires mathematical review. Citations to
supplementary results below explain assumptions and consequences of the
main theorems. The audit makes no claim to cover the whole supplement.

## Conventions

- $p$ is the physical dimension, $D$ the bond dimension and $N=L^2$ the
  number of sites on the square torus. Unless indicated otherwise the tensor
  entries are independent standard complex Gaussians. We write $Z$ for the
  squared norm and take $\epsilon,\eta\in(0,1)$. Relative accuracy for a
  nonnegative target $z$ means $|\widehat z-z|\le\epsilon z$.
- For a retained set $U$ and distinct holes $v,w$ outside it, put $d=d(v,w)$.
  The [cross-ratio](PEPSProofs/FiveFullReadout.lean#L16) uses four partial
  contractions $F$ of **one** sample. With $Uv=U\cup\{v\}$ and similarly for
  $Uw,Uvw$, it is $Q=F(Uvw)F(U)/(F(Uv)F(Uw))$. The
  [cavity difference](PEPSProofs/TorusGaussianPrefix.lean#L21) at $v$ compares
  the normalized states for $Uw$ and $U$ on that sample. Lean uses the full
  trace norm of the difference, with no factor of $1/2$.
- For fixed problem parameters the arithmetic bound holds on **every**
  tensor input and, for samplers, on **every** seed. At fixed input each
  output has the probability of the set of independent uniform seeds that
  return it. [Total variation](PEPSProofs/SequentialSampling.lean#L16)
  is half the sum of the absolute mass differences. For the Born samplers,
  the probability that this distance exceeds $\epsilon$ is over the tensor draw.
- An outer probability bound on a bad set gives a measurable success event.
  A measurable cover of the bad set has the same measure, so its complement
  suffices. See [`good_event`](flagship/FlagshipPaper.lean#L20).
  The [Gaussian model](PEPSProofs/GraphGaussian.lean) and
  [labelled small tori](PEPSProofs/TorusSmall.lean) use probability measures.
- Lean defines logarithms and division even at zero. The probabilistic
  arguments use almost-sure positivity and integrability where needed.
  See [the projected Gaussian law](PEPSProofs/ProjectedFillLaw.lean),
  [readout bounds](PEPSProofs/FiveFullReadout.lean) and
  [the four readouts](PEPSProofs/FixedObservableUniform.lean).
- The [coverage table](../evidence/coverage.tsv) groups entries by label.
  The [Lean report](../evidence/Report.log) gives statements and axiom lists.
  The [direct references](../evidence/direct-uses.tsv) follow constants in
  declaration types and bodies. A module import alone does not establish
  such a reference. The [47 contract checks](release/Contracts.lean) cover
  the earlier range. See [`FlagshipPaper.lean`](flagship/FlagshipPaper.lean)
  for the two updated statements.

## 1. Actual-prefix locality implies efficient norm approximation

[`thm:A`, lines 1090–1097](flagship/theorem_index.tsv#L2) ·
[`thmA`](PEPSProofs/TorusNativeTheorem.lean#L130) ·
[`Circuit.nativePrefix`](PEPSProofs/CircuitNative.lean)

**Conditional.** For $p,D\ge2$, assume positive $C,\beta$ independent
of size. The hypothesis bounds the mean trace norm of the difference
between the actual row-major prefix cavity and its ball truncation by
$C(4r+4)e^{-\beta r}$ for every step and integer $0<r<L/4$.
The [prefix definition](PEPSProofs/TorusGaussianPrefix.lean#L225)
specifies the two sets on the same draw. The labelled formulation treats
$L=1,2$ by exact contraction, preserving self-bonds and parallel bonds.

The evaluator estimates $Z$ to relative accuracy $\epsilon$ with input
failure probability at most $\eta$. Its cost is at most
$K N (N/(\epsilon\eta))^{64\log D/\beta}$ with $K$ depending only on
$p,D,C,\beta$.
The [regular-torus proof](PEPSProofs/CircuitNorm.lean) uses the insertion estimate,
telescoping and a finite sweep. This theorem alone does not prove the locality
premise for arbitrary dimensions.

## 2. Relative norm approximation and two response bounds

[`fd:thm:toruscontours`, lines 1208–1226](flagship/theorem_index.tsv#L3) ·
[`FrontierFive.torusContours`](PEPSProofs/TorusContourTheorem.lean#L28) ·
[reduction](PEPSProofs/TorusContourReduction.lean)

At $p=2,D\ge5,L\ge3$ the exponent $c_D>0$ precedes both the size and tolerances.
One circuit estimates $Z$ within $N(N/(\epsilon\eta))^{c_D}$ operations.
The event $|\widehat Z/Z-1|>\epsilon$ has probability at most $\eta$.

For all retained sets and distinct holes, the maximum of
$\mathbb E|Q-1|^{999/1000}$ and $\mathbb E|\log Q|$ is bounded by $C_\rho\rho^d$.
For $5\le D\le12$ the allowed interval is $991/1000<\rho<1$.
For $D\ge13$ it is $917/1000<\rho<1$. In each clause $C_\rho$ is chosen
before $D,L,U,v,w$.
The reduction proves fractional-moment integrability when applying Jensen's
inequality.

## 3. Full torus at bond dimension five

[`fd:thm:fivefull`, lines 1245–1261](flagship/theorem_index.tsv#L4) ·
[`fiveFullTorus`](PEPSProofs/FiveFullTorusTheorem.lean#L86) ·
[three fields](PEPSProofs/FiveFullTorusTheorem.lean#L29) ·
[sector estimates](PEPSProofs/FrontierGaussianLocalBounds.lean)

For $D=5,p\ge2,L\ge3$, the **sum** $\mathbb E|Q-1|+\mathbb E|\log Q|$ and,
separately, the mean trace norm of the cavity difference are bounded by
$C_p(49/50)^{d/2}$. This holds uniformly in $L,U,v,w$.
The local sector hypotheses of the intermediate reduction are discharged
for the original Gaussian tensors. The final theorem has no outstanding
sector or numerical hypothesis.

The other two fields give a deterministic relative-$\epsilon$ estimate
of $Z$ and the fixed-support outputs, each with polynomial cost and
failure probability at most $\eta$.
The bond-five result expresses the expectation and correlation via real parts.
[Hermitian correlation](PEPSProofs/FiveFullCorrelation.lean) and
[the uniform observable theorem](PEPSProofs/FixedObservableUniformTheorem.lean)
relate these to the complex targets. Entry 6 also covers the full bond-five
dimension range. Only Hermitian observables are asserted here.

## 4. Three low-dimensional cases

[`fd:thm:lowcorner`, lines 1293–1307](flagship/theorem_index.tsv#L5) ·
[`Flagship.Paper.lowCorner`](flagship/FlagshipPaper.lean#L121) ·
[`LowCorner.Response`](PEPSProofs/LowCornerReadout.lean#L94)

With bond dimension first, the pairs are $(D,p)=(3,2),(4,2),(2,3)$.
For every $L\ge3$, fixed $U$ and distinct $v,w$ outside $U$, put
$R=(49/50)^{d/2}$. The proof establishes integrability under the original
Gaussian law and gives the following bounds.

| Quantity | Upper bound |
|---|---:|
| Maximum of $\mathbb E\lvert Q-1\rvert$ and $\mathbb E\lvert\log Q\rvert$ | $200R$ |
| Mean trace norm of the cavity difference at $v$ after adding $w$ | $100R$ |

The [sector proof](PEPSProofs/LowCornerTheorem.lean#L12) supplies the
intermediate decay hypothesis. Lean checks the
[rational comparisons](PEPSProofs/LowCornerTableCheck.lean#L9) for each
pair and each grade from zero through three with `decide +kernel`.

[`NormApproximation`](flagship/FlagshipPaper.lean#L30) gives a deterministic
relative-$\epsilon$ estimate of $Z$ on a measurable event of probability at
least $1-\eta$. [`ObservableApproximation`](flagship/FlagshipPaper.lean#L64)
gives the four simultaneous estimates in entry 6. Each guarantee has its
own evaluator and success event. For the norm, $K\ge0$ and the natural
degree $a$ depend only on the pair. For observables they may also depend on
the fixed support bound $m$. In both cases the
[operation count](flagship/FlagshipResults.lean#L15) is at most
$K(N/(\epsilon\eta))^a$ on every input.

## 5. Low bond dimensions at larger physical dimension

[`fd:thm:fullfrontier`, lines 1402–1416](flagship/theorem_index.tsv#L6) ·
[`FrontierFive.fullFrontier`](PEPSProofs/FullFrontier.lean#L89)

The choices are $D=2,p\ge4$ or $D\in\{3,4,5\},p\ge3$. The positive constants
come before $L\ge3$, the retained set, holes and tolerances. The fixed-exterior
estimate bounds both $\mathbb E|\log Q|$ and the mean trace norm of the
cavity difference by $Ce^{-cd}$. `FullFrontierGuarantees` includes
integrability and a deterministic relative-$\epsilon$ estimate of $Z$ with
failure probability at most $\eta$. Its polynomial cost exponent can be
rounded up to a size-independent natural number.

## 6. Four simultaneous local outputs

[`ext:thm:fullobservables`, lines 1477–1501](flagship/theorem_index.tsv#L7) ·
[`Flagship.Paper.fullObservables`](flagship/FlagshipPaper.lean#L93) ·
[`ObservableApproximation`](flagship/FlagshipPaper.lean#L64) ·
[`Circuit.joint`](PEPSProofs/FiveFullObservables.lean#L63)

Fix $p,D\ge2$ with $(p,D)\ne(2,2)$ and an integer $m\ge1$. The
[dimension split](PEPSProofs/LowCornerAlgorithms.lean#L85) combines entry 4
with the [earlier range](PEPSProofs/FullObservables.lean#L92).
The [polynomial bound](release/CostBounds.lean) gives $K\ge0$ and a natural
degree $a$ before the choice of $L\ge3$, the query or the tolerances.

Choose $X$ with at most $m$ sites, a unit vector at each site of $X$, a
Hermitian observable $O$ on $X$, and Hermitian contractions $A_i,B_j$ at
any two distinct sites. Their separation is unrestricted. Fix these data
and $\epsilon,\eta$ before drawing the tensors. Write $P$ for the product
of the rank-one projections on the chosen vectors, and use normalized
expectations throughout. One deterministic evaluator costs at most
$K(N/(\epsilon\eta))^a$ on every input. For this query, **one measurable
event** of probability at least $1-\eta$ covers all four errors. The first
two guarantees are relative and the last two are additive.

| Target | Maximum absolute error |
|---|---:|
| Projected squared norm $n=\lVert P\psi\rVert^2$ | $\epsilon n$ |
| Born probability $q=n/Z$ | $\epsilon q$ |
| Expectation $\langle O\rangle$ | $\epsilon\lVert O\rVert$ |
| Connected correlation $\langle A_i B_j\rangle-\langle A_i\rangle\langle B_j\rangle$ | $\epsilon$ |

Lean compares the last two real outputs with the complex expressions using
the complex norm. The success event may depend on the prescribed query.

## 7. Sparse Born sampling

[`ext:thm:sampler`, lines 1549–1565](flagship/theorem_index.tsv#L8) ·
[`bornSparseSampling` and its size branches](PEPSProofs/BornSparseSampling.lean) ·
[`sparse_with_circuit`](release/Measurement.lean#L21)

Fix $p\ge2$ and $k$ distinct sites in a prescribed order, at pairwise
distance at least $r\ge2$. The target is their computational-basis Born
marginal. The cited supplementary proposition `ext:prop:tilted` requires
$0<s<1$, $t>1$ and finite ordinary, skipped and measured site costs.
Write $g=(\gamma^{\mathrm B})^{2/r}$. The strict condition
$g(x_s^{\mathrm B}+\theta^{\mathrm B})<1$ is equivalent to the existence of
$x'$ with $g x_s^{\mathrm B}<x'\le1-g\theta^{\mathrm B}$.
[The analytic bound](PEPSProofs/BornTiltCrossRatioDecay.lean) allows each
such point. The [sampler](PEPSProofs/BornSparseSamplingTheorem.lean#L18)
uses the midpoint of this interval at integer separation.

For $k>0,L\ge3$, let $C,\vartheta$ be the prefactor and rate of the
tilted log cross-ratio bound at this midpoint.
Write $X=kpN/(\epsilon\eta)$, $C_1=24C/(1-\vartheta)^2$
and $a=64\log D/(-\log\vartheta)$. The selected radius is at most
$1+4\log(C_1X)/(-\log\vartheta)$, and the cost per draw is at most
$(6p+26) C_1^a kpN X^{2a}$. Almost-sure identification with the normalized
transcript gives probability at most $\eta$ that the actual output law has
total variation distance greater than $\epsilon$ from the target. The
[small tori](PEPSProofs/BornSparseTwoTorus.lean) use exact contractions.
The empty transcript has unit mass and zero cost. It needs no logarithm of $k$.

The [real-parameter version](release/refinements/SparseRates.lean#L238) handles
**every real** $r\ge2$ and every admissible $x'$, including the right endpoint.
Rounding $r$ up to $R$ preserves the graph-distance hypothesis and can only
enlarge the comparison interval. Use the log prefactor $C$ at $R$ and the
requested rate $\vartheta=((\gamma^{\mathrm B})^{2/r}x_s^{\mathrm B}/x')^{1-1/t}$.
The [decay proof](release/refinements/SparseRates.lean#L171) uses the
[Born tilt of the preceding history](PEPSProofs/BornSparseSamplingProbability.lean#L285)
and pins the candidate next label in the cross-ratio. The sampler still
runs at the rounded midpoint rate
$\vartheta_0$. Since $\vartheta_0^2\le\vartheta$, the bounds become

- $C_1=96C/(1-\vartheta)^2$, $b=-\log\vartheta$, $a=128\log D/b$,
- $\ell\le 1+8\log(C_1 X)/b$ with the same cost expression $(6p+26)C_1^a kpN X^{2a}$.

The additive one fits the stated order since $b\le-2\log\vartheta_0\le2\log p$
and $X\ge p$. The theorem gives a measurable success event. The
[small and empty branches](release/refinements/SparseRates.lean#L284-L356)
include the actual output law and the same circuit model. The proof
[directly bounds TV](PEPSProofs/BornSparseSamplingProbability.lean#L407-L445)
and applies Markov's inequality. It does not need the intermediate KL estimate.
The [implementation](PEPSProofs/BornSparseHistoryArithmetic.lean#L61-L66)
switches to exact contraction at $\ell+1\ge\lfloor L/2\rfloor$,
one step earlier than the supplementary proof's cutoff for odd side
lengths. The radius bound allows that step.

## 8. A traced site in every box

[`ext:thm:densebath`, lines 1582–1613](flagship/theorem_index.tsv#L9) ·
[fixed profiles](PEPSProofs/DenseBathFixedProfileTheorem.lean) ·
[ordered measurements](PEPSProofs/DenseBathSamplingTheorem.lean) ·
[execution certificates](release/Measurement.lean#L82)

Take $L\ge3,p\ge2,k\ge1,D\ge\max(64,11k)$. The complement of the
measurement set $X$ must meet [every translate](PEPSProofs/DenseBathFixedProfileTheorem.lean#L20)
of the periodic $k$ by $k$ square, also when $k>L$.
The constants precede $L$, the set $X$, the subset $Y$, and
the prescribed vectors or bases. The polynomial cost at fixed $k,p,D$ is
uniform in the number and positions of measured sites.

1. For any $Y\subseteq X$, project onto a prescribed unit vector at each
   site of $Y$ and trace the other sites. `denseBath_fixedProfile_log_decay`
   gives $\mathbb E|\log Q|\le Ce^{-cd}$ for all retained sets and distinct
   holes, including projected holes. `DenseBathFixedProfileDecay` requires
   integrability.
2. `dense_pair_with_circuit` estimates the unnormalized Born weight and
   normalized probability with one cost. Both have relative error at most
   $\epsilon$ on one measurable event of probability at least $1-\eta$.
3. [`dense_sampler_with_circuit`](release/Measurement.lean#L120) accepts
   prescribed orthonormal bases and any ordered subset of $X$, including
   all of $X$. The TV failure probability at tolerance $\epsilon$ is at
   most $\eta$. The cost includes $2Np^2D^4$ for the fixed change of basis.
   The number $m$ of measurements satisfies $m\le N$. The remaining cost
   is bounded by a polynomial in $m,N$ times
   $1+(mpN^2/(\epsilon\eta))^{64\log D/\beta}$ for fixed decay rate $\beta>0$.

## 9. Fixed and adaptive checkerboard sampling

[`ext:thm:checkerboardsixqubits`, lines 1630–1644](flagship/theorem_index.tsv#L10) ·
[`checkerboard_joint_paper`](StarCertificate/ThroughSeven.lean#L35) ·
[`checkerboard_with_circuits`](release/JointSampling.lean)

The label is historical. The theorem quantifies over **all** $D\ge6,p\ge2$.
Choose the positive constants and natural degree before the even side $L\ge4$,
the color, the tolerances and the protocol. One radius at most
$H\log(N/(\epsilon\eta))$ and one cost bound $B(N/(\epsilon\eta))^d$
work for both branches.

- The fixed branch measures any ordered subset of one color in prescribed
  orthonormal bases. The subset can fill that color.
- The adaptive branch uses previous outcomes to choose an unmeasured site
  of that color and an orthonormal basis, or to stop. The output records the
  stopping depth and the outcomes up to that depth. The protocol has at most
  $N$ steps. The cost excludes execution of the external protocol itself.

For each protocol fixed before the draw, the probability that the output law
differs from its Born law by more than $\epsilon$ in TV is at most $\eta$.
The good event can depend on the protocol. The
[paper form](PEPSProofs/CheckerboardJointComplexity.lean#L158) gives both
output laws and costs under the original tensor law. The
[105 tested pairs](../evidence/joint/paper/parameters.tsv) specialize the
universal theorem. Each checks the full paper conclusion. The
[joining proof](StarCertificate/ThroughSeven.lean#L13) uses the following
numerical evidence.

- For $D=6,p=2$, eight families of integer rows generate the star witnesses.
  The program checks 211,281 rows and the corresponding Lean modules.
- The binary $D=7$ branch uses `certifiedSpinChecks`, `seven_strip_checks`,
  `seven_windows`, `seven_window_budget`, `SevenBoundary.routed_cuts` and
  [`polygonSeries_seven`](PEPSProofs/CheckerboardSevenPolygonCertificate.lean#L80).
  Its polygon-series bound is $35118/10^6$ from verified directional counts.
  The message about lengths 20 through 106 in `check_seven_bond_windows.py`
  concerns the alternative `PolygonCounts` assumption in
  [the historical prefix comparison](PEPSProofs/CheckerboardSevenBondPrefix.lean).
  The joining proof uses the
  [closing-digit argument](PEPSProofs/CheckerboardSevenPolygonPacked.lean#L97).
- [`ThroughEight`](StarCertificate/ThroughEight.lean) assembles the remaining
  cases, including the higher-physical-dimension routes. The audits check both
  the algebraic claims and the explicit direct references in these joins.

## 10. Constant bias

[`bias:thm:constant`, lines 1687–1703](flagship/theorem_index.tsv#L11) ·
[`BiasConstant.fixed_bias`](PEPSProofs/BiasConstantFixed.lean) ·
[`fixed_bias_certified`](release/SuccessEvents.lean#L95)

The entries are independent copies of $\mu+\sigma g$ with standard complex
Gaussian $g$, complex $\mu$, real $\sigma>0$ and **inclusive** threshold
$|\mu|/\sigma\ge6$. Here $p=D=2,L\ge4$.
The estimator is positive for every input, and the probability of its measurable
relative-accuracy event for $Z$ is at least $1-\eta$. A single bound
$K N(N/(\epsilon\eta))^a$ works for all allowed bias ratios, with an
absolute constant $K$ and $a=64\log 2/(-\log(499/500))$.
The proof goes through the torus size bound and the marked Wick estimate.
[The arithmetic proof](PEPSProofs/CircuitBias.lean) includes the positive
fallback and the cost of the radius scan.

## 11. Phase cancellation

[`thm:phase`, lines 1769–1781](flagship/theorem_index.tsv#L12) ·
[`thmPhase`, `thmPhase_labelled` and `thmPhase_torus`](PEPSProofs/PhaseGaussian.lean#L280)

Here $s$ is $Z$ divided by the sum of the moduli of the double-layer
weights in a fixed virtual basis. For $p=2$ and $D\ge1$ on a finite loopless
graph with $N$ vertices and $m$ edges, $\mathbb E\sqrt{s}\le\pi^{N/2}D^{-m/2}$.
The labelled formulation allows parallel edges. On the
[labelled torus](PEPSProofs/PhaseGaussian.lean#L347) with $D\ge2$,
$\gamma_D=\log(D^2/\pi)>0$ and the event $s>e^{-\gamma_DN/2}$ has probability
at most $e^{-\gamma_DN/4}$. The [reciprocal moments](PEPSProofs/PhaseReciprocalMoments.lean)
and [sign estimate](PEPSProofs/Sign.lean) control the inverse absolute sum.

## 12. Invertible gauges, grouping and paired sampling

[`thm:invertiblegrouping`, lines 1832–1849](flagship/theorem_index.tsv#L13) ·
[fixed and growing budgets](PEPSProofs/GaugeGroupingSignTheorem.lean) ·
[paired sampling](PEPSProofs/GaugeGroupingSamplingCertificate.lean) ·
[additional event and optimality checks](release/Grouping.lean)

Take $p,D\ge2$. Opposite ends of a virtual bond receive mutually inverse
complex-linear maps. The bra receives their complex conjugates. The
[gauge action](PEPSProofs/GaugeGroupingGaugeAction.lean) preserves the state.
There is no condition-number restriction. A grouping is a label map, with
the size bound $B$ on each monochromatic connected component. Taking the
vertices themselves as available labels suffices to encode every partition.
The [real grouped sign](PEPSProofs/GaugeGroupingTorusProbability.lean#L47)
divides $Z$ by the sum of the absolute real parts of the grouped weights on
the crossing bonds.

For fixed $B\ge1$, positive $c,c'$ and a size threshold precede all sufficiently
large $L$. The event controls all admissible label maps and gauges at once,
including input-dependent choices. The probability that the supremum exceeds
$e^{-cN}$ is at most $e^{-c'N}$. The
[large-sign event](PEPSProofs/GaugeGroupingTorusProbability.lean) is open
and its existential form agrees with the supremum test.

For positive integer $B(N)$ with $B(N)\log\log N/\log N\to0$, the Lean
statement includes **eventual positivity** of $g_N$ as well as
$\log g_N/\log N\to1$. This matters because the real logarithm in Lean is
also defined on nonpositive arguments. The bound $2^{-g_N}$ holds with
probability at least $1-e^{-g_N/4}$. `growing_sampling_event` proves
$g_N>1$ eventually and uses $b=g_N\log2$. Intersecting with $Z>0$ preserves
the probability. The fixed-budget event uses $b=cN$.

The cited supplementary corollary `cor:gaugeideal` concerns sampling
conditional on the input. For $Z>0$ let $s$ denote the real grouped sign.
Success means relative error at most $\epsilon$ for $0<\epsilon<1$.

- For paired weights $w_j$, every fixed proposal covering the nonzero weights
  gives an unbiased mean of $M>0$ independent draws. The actual PMF
  $q_j=|w_j|/\sum_i|w_i|$ minimizes the variance for every $M$ and attains
  relative mean-square error $(s^{-2}-1)/M$ with sign $s>0$.
- For the independent optimal proposal with $s\le1/2$, success probability is
  zero if $(1+\epsilon)Ms<1$. If $0<\delta<2$ and $M\le s^{-2+\delta}$, it is
  at most $3\sqrt{s}+2s^{\delta/2}$. When $s\le e^{-b}\le1/2$ and
  $M\le\exp((2-\delta)b)$, the [success bound](release/Grouping.lean#L54)
  is $3e^{-b/2}+2e^{-b\delta/2}$.
- For [adaptive proposals](PEPSProofs/GaugeGroupingAdaptiveSampling.lean),
  the proposals have full support. The conditional law is specified given
  each past on a standard Borel probability space. The block map, gauges
  and proposal can change at each step. The relative mean-square error is
  at least $(e^{2b}-1)/M$ as a nonnegative extended integral. The separate
  conditional-mean statement requires integrability. The independent
  optimal-proposal success bound is not asserted for adaptive draws.

## 13. The amplitude obstruction at every fixed power

[`amp:thm:finitepowers`, lines 2000–2023](flagship/theorem_index.tsv#L14) ·
[`AmplitudeFinitePowers.finite_powers`](PEPSProofs/AmplitudeFinitePowersAllOrders.lean#L62) ·
[domain and sizes](PEPSProofs/AmplitudeFinitePowersReduction.lean#L15)

Use $p=1$ under the original law. Fix an integer $h\ge1$ before taking
$D$ large.
The two holes are distinct and nonadjacent, with $L\ge6$ and
$n=L^2-2$ other sites active.
The truncated last actual prefix requires $1\le r$ and $4r<L$, and has
$n=2r(r+1)$. The same size-independent constants work in both geometries.
The proof uses $c=e^{-48}$ and $C=60$ in the lower bound
$c\exp(-Cn/D^h)$ for both the expected impurity $\mathbb E(1-P)$ and
the mean trace-norm error, where $P$ is the corresponding cavity purity.

For sufficiently large $D$, the mean trace-norm error exceeds one when
$L^2\le D^h$ in the two-hole case or $r^2\le D^h$ in the prefix case.
In the latter case the [signed gap](PEPSProofs/AmplitudeFinitePowersGap.lean#L19)
exceeds $1/4$. It is the expected local log insertion minus the full one.
The uniform limits use the condition $n\le D^h$ with $n$ as defined above.
As $D$ grows, the expected purity tends to zero, both mean trace-norm
errors tend to two and the signed gap tends to Euler's constant.
The higher-order correction terms mentioned in the manuscript belong to a
separate corollary.

## 14. Log norm per site

[`thm:striplog`, lines 2397–2407](flagship/theorem_index.tsv#L15) ·
[`StripLog.stripLog`](PEPSProofs/StripLogTheorem.lean) ·
[logarithm accounting](PEPSProofs/CircuitStrip.lean) ·
[`Circuit.stripArithmetic`](PEPSProofs/CircuitStripArithmetic.lean)

For $p=D=2,L\ge3$ and zero mean, two constructions give the claimed order.
Each row bounds the per-site error outside an event of probability at most
$\eta$ under the original law.

| Operations | Budget | Error bound |
|---|---:|---|
| Arithmetic and comparisons, using input-independent constants | $2506N^9$ | $2/\log N+\log(8/\eta)/N$ |
| Arithmetic with two unit-cost logarithms | $2500N^9$ | $2/\log N+\log(2/\eta)/N$ |

The first circuit works for every $0<\eta<1$ and uses no logarithm of a
tensor-dependent input. Here $\log(8/\eta)\le3\log(2/\eta)$.
The [width parameter](PEPSProofs/StripLogBudget.lean#L12) includes the
separator and equals $\min(L,\lfloor\log_2N\rfloor+1)$. The formal proof
uses its own choice of width and restoration estimate to obtain the stated
rate. The theorem concerns the error in $\log Z$ divided by $N$.

## 15. Sums of signed local products

[`thm:signedlocalproducts`, lines 2423–2439](flagship/theorem_index.tsv#L16) ·
[`SignedLocalProduct.signed_local_products`](PEPSProofs/SignedLocalProductTheorem.lean#L48) ·
[mean lower bound](PEPSProofs/SignedLocalProductMean.lean)

At $p=D=2$, [each term](PEPSProofs/SignedLocalProductTransfer.lean#L23)
is a finite product of complex-valued measurable factors. Each factor
depends only on the tensors in a prescribed radius-$r$ ball. Both the
factor and the ball are fixed before the draw. Different summands can have
different finite numbers of factors.
The formal sequence uses $L=n+1$. The value at $L=1$ does not affect either
limit. Eventual $K\ge1$ and nonnegative integer radii include the manuscript's
positive choices.

Both small-order hypotheses are retained, $r=o(\log N/\log\log N)$ and
$K^2(r+1)=o(\log N)$. For each fixed $0<\epsilon<1$ the probability of
relative error **strictly below** $\epsilon$ tends to zero. The lower limit of
the mean relative error is at least one. The mean is a nonnegative extended
integral, so it can be infinite without being replaced by zero.

## Arithmetic model and exclusions

[`Builds`](PEPSProofs/ArithmeticCircuit.lean) is an inductive straight-line
calculation on functions of the entire tensor input. The abstract rule
starts from a specified input set. In the theorem instances
[`rows`](PEPSProofs/ArithmeticCircuit.lean#L48) and
[`nativeRows`](PEPSProofs/CircuitNative.lean#L32) restrict initial wires to
actual tensor coordinates. A free scalar is constant over the whole input space.
Reading existing wires, reusing them and projecting a real part are free.
Addition, subtraction, multiplication, division, conjugation and a threshold
comparison cost one each. A threshold chooses between two fixed constants.
Division at zero uses Lean's total operation. Exceptional branches are counted.

[The evaluator predicates](PEPSProofs/CircuitCertificate.lean) bind the
returned values and a fixed counter to one circuit derivation. The counter
bounds the required number of gates, including shared work across outputs.
A reported counter alone gives no such certificate. The
[capacity argument](PEPSProofs/CircuitCapacity.lean) rules out a free shift
and a pair of different shifts at a one-gate budget. It permits sharing one
shift across duplicate outputs. The exact squared norm cannot be a zero-cost
return on the tested input wires.

[The sampler certificate](PEPSProofs/CircuitSampling.lean) pays for
preprocessing, the full vector of weights at each visited history and
the executed comparisons and subtractions. Skipping a bin costs two and a
successful comparison costs one. A run of positive length cannot have a zero
counter. Fixed basis changes are paid once. Adaptive rotations are paid on
active steps. Padded steps after stopping still pay for their scans. The
stopped record discards the padding.

[Finite instruction programs](release/refinements/Registers.lean) give a
second interpretation of the cost. The
[`program` theorem](release/refinements/Registers.lean#L367) turns every `Builds`
derivation of budget $n$ into one list of at most $n$ instructions with fixed
readouts. Every instruction costs between one and twelve real operations.
The [guarded division](release/refinements/Registers.lean#L64) uses four
at a zero divisor and twelve otherwise. Both real quotients carry proofs
that their denominator is nonzero. The
[`estimator`](release/refinements/Registers.lean#L373) and
[`sampler`](release/refinements/Registers.lean#L480) theorems relate the
returned values to that execution. In particular the sampler
uses a single preprocessing program and programs indexed by the past.
It returns the same result on each seed and charges at least one operation
per draw, with real cost at most twelve times the reported budget.

These are nonuniform, per-execution scalar arithmetic bounds for fixed public
parameters. Dispatch by a discrete history, indexing and the prescribed
postprocessing are free. In the theorem instances the final map is the identity
or the protocol's truncation of the record. For $m$ steps there can be as many
as $\sum_{t<m}p^t$ different histories at which to dispatch. No polynomial bound
on the total size of this family or uniform procedure for constructing it is
asserted. The model allows real and complex constants fixed before the
input and external independent uniforms for sampling. The bounds exclude
bit complexity, numerical stability, random-bit generation, circuit
synthesis and the time taken by Lean to check the proofs.
