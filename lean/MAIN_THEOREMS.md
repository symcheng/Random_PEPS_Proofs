# Main-text statement review

The scope is the **14 theorem environments before the Supplemental Material** in
the 10 December 2026 manuscript. The reference file has SHA-256
`30f23ab884ca7653898829390bacfec4843929823d38a8aa719973baed7d7965`.
The [index](theorem_index.tsv) records its labels and line ranges in order.
The reference text is outside this distribution.

Matching each result to a Lean proposition requires mathematical review.
Lean checks the proposition and its proof. The [label map](check_coverage.py) fixes
66 distinct entry points, including supporting results and negative tests.
[Contracts.lean](release/Contracts.lean) independently specifies 47 type and behavior
checks. A further 28 theorems in the release checks tie the algorithms to their
outputs and establish measurability, sampling and cost properties. The extended
audit includes 10 more results for sparse sampling and 22 for arithmetic
programs. Counts of auxiliary lemmas and checks do not increase the number
of manuscript theorems.

## Conventions

- On the torus $N=L^2$. Except where the theorem changes the law, inputs are
  independent standard complex Gaussian entries. Accuracy and failure parameters
  are in $(0,1)$ when both occur. A relative error guarantee applies to the
  squared norm $Z$, or to the indicated Born quantity.
- For fixed problem parameters the arithmetic bound concerns evaluation on
  **every** tensor input. A probability statement concerns the indicated draw.
  Sampler costs also quantify over **every** uniform seed. The output law is
  obtained by integrating over independent uniform coordinates.
- A bound on the outer probability of a bad set suffices for a measurable success
  event. A measurable cover of the bad set has the same measure, so its complement
  is such an event. See mathlib's `toMeasurable` and `measure_toMeasurable`.
  When a result states a lower bound directly, see the indicated measurability
  result. The [Gaussian model](PEPSProofs/GraphGaussian.lean) and
  [labelled small tori](PEPSProofs/TorusSmall.lean) use probability measures.
- Real logarithms and division in Lean are total. The proofs of statements about
  probability ratios and logarithms use almost-sure positivity and integrability.
  For example, see [the projected Gaussian law](PEPSProofs/ProjectedFillLaw.lean),
  [readout bounds](PEPSProofs/FiveFullReadout.lean) and
  [the four readouts](PEPSProofs/FixedObservableUniform.lean).
- The accompanying archive has machine-generated statements, direct references
  and axiom lists under `evidence/joint/paper/`. It also includes a shortest
  reference path from each entry to each project module it reaches. Paths refer
  to constants occurring in a type or value. Import edges are in a separate file.

## 1. Actual-prefix locality implies efficient norm approximation

[`thm:A`, lines 1178–1185](theorem_index.tsv#L2) ·
[`thmA`](PEPSProofs/TorusNativeTheorem.lean#L130) ·
[`Circuit.nativePrefix`](PEPSProofs/CircuitNative.lean)

**Conditional.** For $p,D\ge2$, the premise gives positive $C,\beta$ and the
mean trace-norm bound $C(4r+4)e^{-\beta r}$ on the difference between the actual
row-major prefix cavity and its ball truncation for every step and integer
$0<r<L/4$. The [prefix definition](PEPSProofs/TorusGaussianPrefix.lean#L225)
specifies the two sets on the same draw. The labelled formulation treats
$L=1,2$ by exact contraction, preserving self-bonds and parallel bonds.

The same evaluator has input failure probability at most $\eta$ and cost at most
$K N (N/(\epsilon\eta))^{64\log D/\beta}$, with $K$ independent of $L,\epsilon,\eta$.
The [regular-torus proof](PEPSProofs/CircuitNorm.lean) uses the insertion estimate,
telescoping and a finite sweep. This theorem alone does not prove the locality
premise for arbitrary dimensions.

## 2. Relative norm approximation and two response bounds

[`fd:thm:toruscontours`, lines 1294–1312](theorem_index.tsv#L3) ·
[`FrontierFive.torusContours`](PEPSProofs/TorusContourTheorem.lean#L28) ·
[reduction](PEPSProofs/TorusContourReduction.lean)

At $p=2,D\ge5,L\ge3$ the exponent $c_D>0$ precedes both the size and tolerances.
One circuit computes the returned relative norm estimate within
$N(N/(\epsilon\eta))^{c_D}$ operations. The failure event uses
$|\widehat Z/Z-1|>\epsilon$.

For all retained sets and distinct holes, the maximum of
$\mathbb E|Q-1|^{999/1000}$ and $\mathbb E|\log Q|$ is bounded by $C_\rho\rho^d$.
The intervals are open. The lower endpoint is $991/1000$ for $5\le D\le12$
and $917/1000$ for $D\ge13$. In each clause $C_\rho$ is chosen before $D$.
The reduction proves fractional-moment integrability when applying Jensen's
inequality.

## 3. Full torus at bond dimension five

[`fd:thm:fivefull`, lines 1330–1346](theorem_index.tsv#L4) ·
[`fiveFullTorus` and its three fields](PEPSProofs/FiveFullTorusTheorem.lean#L29) ·
[sector estimates](PEPSProofs/FrontierGaussianLocalBounds.lean)

For $D=5,p\ge2,L\ge3$, the **sum** of the first absolute and absolute log
responses and, separately, the mean cavity difference have the bound
$C_p(49/50)^{d/2}$. Both holes are outside the arbitrary retained set.
The local sector hypotheses of the intermediate reduction are discharged
for the original Gaussian tensors. The final theorem has no outstanding
sector or numerical hypothesis.

The other two fields give the norm estimate and the fixed-support outputs.
The bond-five result expresses the expectation and correlation via real parts.
[Hermitian correlation](PEPSProofs/FiveFullCorrelation.lean) and
[the uniform observable theorem](PEPSProofs/FixedObservableUniformTheorem.lean)
relate these to the complex targets. Entry 5 also covers the full bond-five
dimension range. Only Hermitian observables are asserted here.

## 4. Low bond dimensions at larger physical dimension

[`fd:thm:fullfrontier`, lines 1455–1469](theorem_index.tsv#L5) ·
[`FrontierFive.fullFrontier`](PEPSProofs/FullFrontier.lean#L89)

The choices are $D=2,p\ge4$ or $D\in\{3,4,5\},p\ge3$. The positive constants
come before $L\ge3$, the retained set, holes and tolerances. The fixed-exterior
estimate yields exponential decay of both the absolute log response and mean
trace distance. `FullFrontierGuarantees` includes the integrability statements
and a counted deterministic relative norm estimate. The exponent can be
rounded up to a size-independent natural number.

## 5. Four simultaneous local outputs

[`ext:thm:fullobservables`, lines 1529–1553](theorem_index.tsv#L6) ·
[`FrontierFive.fullObservables`](PEPSProofs/FullObservables.lean#L92) ·
[`Circuit.joint`](PEPSProofs/FiveFullObservables.lean#L63)

For $L\ge3$ the ranges are $p=2,D\ge5$, $p=3,D\ge3$, and $p\ge4,D\ge2$.
Choose a support of at most $m$ sites, unit projection vectors, a supported
Hermitian $O$, distinct sites and Hermitian contractions $A_i,B_j$ before
the draw. Their distance is unrestricted. The same evaluator and one joint
failure bound cover the projected squared norm, Born probability,
normalized expectation and connected correlation. The first two errors
are relative. The other tolerances are $\epsilon\lVert O\rVert$ and $\epsilon$.
The proof uses one shared circuit budget for all four outputs.
[Polynomial bounds](release/CostBounds.lean) quantify the constant and
natural degree before $N,\epsilon,\eta$ for fixed $p,D,m$.

## 6. Sparse Born sampling

[`ext:thm:sampler`, lines 1600–1616](theorem_index.tsv#L7) ·
[`bornSparseSampling` and its size branches](PEPSProofs/BornSparseSampling.lean) ·
[`sparse_with_circuit`](release/Measurement.lean#L21)

Use $p\ge2$, an ordered injection of $k$ sites, separation $r\ge2$,
and the strict tilted percolation inequality. The three finite-cost conditions,
$0<s<1$ and $t>1$ are the hypotheses of the cited tilt proposition (reference lines 7678–7696).
[The analytic bound](PEPSProofs/BornTiltCrossRatioDecay.lean) permits each
admissible comparison point. The [sampler](PEPSProofs/BornSparseSamplingTheorem.lean#L18)
uses integer distances and chooses the midpoint of that interval. The
first bounds below refer to the midpoint at integer separation.

For $k>0,L\ge3$ write $X=kpN/(\epsilon\eta)$, $C_1=24C/(1-\vartheta)^2$
and $a=64\log D/(-\log\vartheta)$. The selected radius is at most
$1+4\log(C_1X)/(-\log\vartheta)$, and the cost per draw is at most
$(6p+26) C_1^a kpN X^{2a}$. Almost-sure identification with the normalized
transcript gives the TV failure bound for the actual return law. The
[small tori](PEPSProofs/BornSparseTwoTorus.lean) use exact contractions.
The empty transcript has unit mass and zero cost. It needs no logarithm of $k$.

The [real-parameter version](release/refinements/SparseRates.lean#L238) handles
**every real** $r\ge2$ and every admissible $x'$, including the right endpoint.
The existence of $x'$ is equivalent to the strict percolation condition.
Rounding $r$ up to $R$ preserves the graph-distance hypothesis and can only
enlarge the comparison interval. Use the log prefactor $C$ at $R$ and the
requested rate $\vartheta=((\gamma^{\mathrm B})^{2/r}x_s^{\mathrm B}/x')^{1-1/t}$.
The [decay proof](release/refinements/SparseRates.lean#L171) gives this pair
for each history. The sampler still runs at the rounded midpoint rate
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
one step earlier for odd side lengths. The radius bound allows that step.

## 7. A traced site in every box

[`ext:thm:densebath`, lines 1632–1663](theorem_index.tsv#L8) ·
[fixed profiles](PEPSProofs/DenseBathFixedProfileTheorem.lean) ·
[ordered measurements](PEPSProofs/DenseBathSamplingTheorem.lean) ·
[execution certificates](release/Measurement.lean#L82)

Take $L\ge3,p\ge2,k\ge1,D\ge\max(64,11k)$. The traced site must occur
in **every translate** of the periodic $k$ by $k$ square, also when
$k>L$. The constants precede $L$, the set $X$, its subprofile $Y$, and
the prescribed vectors or bases.

1. `denseBath_fixedProfile_log_decay` controls the absolute log cross-ratio
   for all retained sets and distinct holes, including projected holes.
   `DenseBathFixedProfileDecay` requires integrability.
2. `dense_pair_with_circuit` computes the unnormalized Born weight and
   normalized probability with one cost and one measurable good event.
3. `dense_sampler_with_circuit` gives TV failure at most $\eta$ at tolerance
   $\epsilon$. The bound includes $2Np^2D^4$ for the fixed change of basis.
   It gives $m\le N$ for the number of measurements and displays the cost as
   a fixed power of $mpN^2/(\epsilon\eta)$ times polynomial factors.

## 8. Fixed and adaptive checkerboard sampling

[`ext:thm:checkerboardsixqubits`, lines 1678–1692](theorem_index.tsv#L9) ·
[`checkerboard_joint_paper`](StarCertificate/ThroughSeven.lean#L35) ·
[`checkerboard_with_circuits`](release/JointSampling.lean)

The label is historical. The theorem quantifies over **all** $D\ge6,p\ge2$.
Choose the positive constants and natural degree before the even side $L\ge4$,
the color, the tolerances and the protocol. One radius at most
$H\log(N/(\epsilon\eta))$ works for both branches. A fixed branch can measure
the entire color. The adaptive one may change site and basis from previous
outcomes or stop. Its output records the stopping depth and the outcomes up to
that depth. The TV guarantee holds for each protocol fixed before the tensors
are drawn. It does not take a simultaneous supremum over protocols after the
draw. The external protocol's own work is excluded, as in the statement.

The two input laws and counts are written out in [the paper form](PEPSProofs/CheckerboardJointComplexity.lean#L158).
The 105 tested parameter pairs are specializations of the universal theorem.
Each checks the full paper conclusion. The [joining proof](StarCertificate/ThroughSeven.lean#L13)
uses the following numerical evidence.

- For $D=6,p=2$, eight families of integer rows generate the star witnesses.
  The program checks 211,281 rows and the corresponding Lean modules.
- The binary $D=7$ branch uses `certifiedSpinChecks`, `seven_strip_checks`,
  `seven_windows`, `seven_window_budget`, `SevenBoundary.routed_cuts` and
  [`polygonSeries_seven`](PEPSProofs/CheckerboardSevenPolygonCertificate.lean#L80).
  Its polygon-series bound is $35118/10^6$ from verified directional counts.
  The message about lengths 20 through 106 in `check_seven_bond_windows.py`
  concerns the alternative `PolygonCounts` assumption in
  [the historical prefix comparison](PEPSProofs/CheckerboardSevenBondPrefix.lean).
  The joining proof uses the [closing-digit argument](PEPSProofs/CheckerboardSevenPolygonPacked.lean#L97).
- [`ThroughEight`](StarCertificate/ThroughEight.lean) assembles the remaining
  cases, including the higher-physical-dimension routes. The audits check both
  the algebraic claims and the explicit direct references in these joins.

## 9. Constant bias

[`bias:thm:constant`, lines 1734–1750](theorem_index.tsv#L10) ·
[`BiasConstant.fixed_bias`](PEPSProofs/BiasConstantFixed.lean) ·
[`fixed_bias_certified`](release/SuccessEvents.lean#L95)

The shifted samples are $\mu+\sigma g$ with complex $\mu$, real $\sigma>0$,
and **inclusive** threshold $|\mu|/\sigma\ge6$. Here $p=D=2,L\ge4$.
The estimator is positive for every input, and the probability of its measurable
relative-accuracy event is at least $1-\eta$. A single constant works for all
allowed bias ratios, with exponent $64\log 2/(-\log(499/500))$.
The proof goes through the torus size bound and the marked Wick estimate.
[The arithmetic proof](PEPSProofs/CircuitBias.lean) includes the positive
fallback and the cost of the radius scan.

## 10. Phase cancellation

[`thm:phase`, lines 1816–1829](theorem_index.tsv#L11) ·
[`thmPhase`, `thmPhase_labelled` and `thmPhase_torus`](PEPSProofs/PhaseGaussian.lean#L280)

At $p=2$ the finite-graph assertion is $\mathbb E\sqrt{s}\le\pi^{N/2}D^{-m/2}$.
The labelled-edge formulation allows parallel edges. The manuscript restricts
the finite graph to have no self-loops. On the labelled torus with $D\ge2$,
$\gamma_D=\log(D^2/\pi)>0$ and the event $s>e^{-\gamma_DN/2}$ has probability
at most $e^{-\gamma_DN/4}$. The [reciprocal moments](PEPSProofs/PhaseReciprocalMoments.lean)
and [sign estimate](PEPSProofs/Sign.lean) control the inverse absolute sum.

## 11. Invertible gauges, grouping and paired sampling

[`thm:invertiblegrouping`, lines 1879–1896](theorem_index.tsv#L12) ·
[fixed and growing budgets](PEPSProofs/GaugeGroupingSignTheorem.lean) ·
[paired sampling](PEPSProofs/GaugeGroupingSamplingCertificate.lean) ·
[additional event and optimality checks](release/Grouping.lean)

Take $p,D\ge2$. Opposite ends of a virtual bond receive mutually inverse
complex-linear maps. The bra receives their complex conjugates. The
[gauge action](PEPSProofs/GaugeGroupingGaugeAction.lean) preserves the state.
There is no condition-number restriction. A grouping is a label map, with
the size bound $B$ on each monochromatic connected component. Taking the
vertices themselves as available labels suffices to encode every partition.

For fixed $B\ge1$, positive $c,c'$ and a size threshold precede all sufficiently
large $L$. The event controls all admissible label maps and gauges at once,
including input-dependent choices. The probability that the supremum exceeds
$e^{-cN}$ is at most $e^{-c'N}$. The [large-sign event](PEPSProofs/GaugeGroupingTorusProbability.lean)
is open and its existential form agrees with the supremum test.

For positive integer $B(N)$ with $B(N)\log\log N/\log N\to0$, the Lean
statement includes **eventual positivity** of $g_N$ as well as
$\log g_N/\log N\to1$. This matters because the real logarithm in Lean is
also defined on nonpositive arguments. The bound $2^{-g_N}$ holds with
probability at least $1-e^{-g_N/4}$. `growing_sampling_event` proves
$g_N>1$ eventually and uses $b=g_N\log2$. Intersecting with $Z>0$ preserves
the probability. The fixed-budget event uses $b=cN$.

The following consequences implement the cited sampling corollary (reference lines 14331–14349).

- For paired weights $w_j$, every fixed proposal covering the nonzero weights
  gives an unbiased mean of $M>0$ independent draws. The actual PMF
  $q_j=|w_j|/\sum_i|w_i|$ minimizes the variance for every $M$ and attains
  relative mean-square error $(s^{-2}-1)/M$ with sign $s>0$.
- For the independent optimal proposal with $s\le1/2$, success probability is
  zero if $(1+\epsilon)Ms<1$. If $0<\delta<2$ and $M\le s^{-2+\delta}$, it is
  at most $3\sqrt{s}+2s^{\delta/2}$. The same event gives the explicit
  exponential bound for $M\le\exp((2-\delta)b)$.
- For [adaptive proposals](PEPSProofs/GaugeGroupingAdaptiveSampling.lean),
  the proposals have full support. The conditional law is specified given
  each past on a standard Borel probability space. The block map, gauges
  and proposal can change at each step. The relative mean-square error is
  at least $(e^{2b}-1)/M$ as a nonnegative extended integral. The separate
  conditional-mean statement requires integrability. The independent
  optimal-proposal success bound is not asserted for adaptive draws.

## 12. The amplitude obstruction at every fixed power

[`amp:thm:finitepowers`, lines 2045–2068](theorem_index.tsv#L13) ·
[`AmplitudeFinitePowers.finite_powers`](PEPSProofs/AmplitudeFinitePowersAllOrders.lean#L62) ·
[domain and sizes](PEPSProofs/AmplitudeFinitePowersReduction.lean#L15)

Use $p=1$ under the original law. Fix $h\ge1$ before taking $D$ large.
The two nonadjacent holes require $L\ge6$ and have $n=L^2-2$.
The truncated last actual prefix requires $1\le r$ and $4r<L$, and has
$n=2r(r+1)$. The same size-independent constants work in both geometries.
The proof uses $c=e^{-48}$ and $C=60$ in the lower bound
$c\exp(-Cn/D^h)$ for the expected impurity and trace-norm error.

The constant-error conclusions use $L^2\le D^h$ or $r^2\le D^h$, respectively.
For the uniform limit statement the bound is instead on the displayed
$n\le D^h$. The expected purity tends to zero and both mean errors tend to
two. The signed gap, in the local-minus-full order, tends to Euler's constant.
The higher-order correction terms mentioned in the manuscript belong to a
separate corollary.

## 13. Log norm per site

[`thm:striplog`, lines 2437–2447](theorem_index.tsv#L14) ·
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
The [strip width](PEPSProofs/StripLogBudget.lean) is
$\min(L,\lfloor\log_2N\rfloor+1)$. These proofs establish the existence
and rate in the theorem. They use a different restoration estimate from the
specific $K_w$ construction discussed after the theorem.

## 14. Sums of signed local products

[`thm:signedlocalproducts`, lines 2463–2479](theorem_index.tsv#L15) ·
[`SignedLocalProduct.signed_local_products`](PEPSProofs/SignedLocalProductTheorem.lean#L48) ·
[mean lower bound](PEPSProofs/SignedLocalProductMean.lean)

At $p=D=2$, each term is a finite product of complex-valued measurable
factors. Their centers and dependence on local balls are prescribed before
the input. Different summands can have different finite numbers of factors.
The formal sequence uses $L=n+1$. The value at $L=1$ does not affect either
limit. Eventual $K\ge1$ and nonnegative integer radii include the manuscript's
positive choices.

Both small-order hypotheses are retained, $r=o(\log N/\log\log N)$ and
$K^2(r+1)=o(\log N)$. For each fixed $0<\epsilon<1$ the probability of
**strict** relative error below $\epsilon$ tends to zero. The lower limit of
the mean relative error is at least one. The mean is a nonnegative extended
integral, so it can be infinite without being replaced by zero.

## Arithmetic model and exclusions

[`Builds`](PEPSProofs/ArithmeticCircuit.lean) is an inductive straight-line
calculation on functions of the entire tensor input. The abstract rule starts from a specified input set. In the theorem instances
[`rows`](PEPSProofs/ArithmeticCircuit.lean#L48) and
[`nativeRows`](PEPSProofs/CircuitNative.lean#L32) restrict initial wires to
actual tensor coordinates. A free scalar is constant over the whole input space.
Reading existing wires, reusing them and projecting a real part are free.
Addition, subtraction, multiplication, division, conjugation and a threshold
comparison cost one each. A threshold chooses between two fixed constants.
Division at zero uses Lean's total operation. Exceptional branches are counted.

[The evaluator predicates](PEPSProofs/CircuitCertificate.lean) bind the
returned value and counter to one derivation, with shared outputs computed at
the same time. A writer counter alone gives no such certificate. The
[capacity argument](PEPSProofs/CircuitCapacity.lean) rules out a free shift
and a pair of different shifts at a one-gate budget. It permits sharing one
shift across duplicate outputs. The exact squared norm cannot be a zero-cost
return on the tested input wires.

[The sampler certificate](PEPSProofs/CircuitSampling.lean) pays for
preprocessing, the full probability vector at each visited history and
the executed comparisons and subtractions. Skipping a bin costs two and a
successful comparison costs one. A run of positive length cannot have a zero
counter. Fixed basis changes are paid once. Adaptive rotations are paid on
active steps. Padded steps after stopping still pay for their scans. The
stopped record discards the padding.

[Finite instruction programs](release/refinements/Registers.lean) give a second
interpretation of the cost. The `program` theorem turns every `Builds`
derivation of budget $n$ into one list of at most $n$ instructions with fixed
readouts. Every instruction costs between one and twelve real operations.
The [guarded division](release/refinements/Registers.lean#L64) uses four
at a zero divisor and twelve otherwise. Both real quotients carry proofs
that their denominator is nonzero. The `estimator` and `sampler` theorems
relate the returned values to that execution. In particular the sampler
uses a single preprocessing program and programs indexed by the past.
It returns the same result on each seed and charges at least one operation
per draw, with real cost at most twelve times the reported budget.

These are nonuniform, per-execution scalar arithmetic bounds for fixed public
parameters. Dispatch by a discrete history, indexing and the prescribed
postprocessing are free. In the theorem instances the final map is the identity
or the protocol's truncation of the record. For $m$ steps there can be as many
as $\sum_{t<m}p^t$ different histories at which to dispatch. No polynomial bound
on the total size of this family or uniform procedure for constructing it is
asserted. The
model allows real and complex constants fixed before the input, and external
independent uniforms for sampling. It makes no bit-complexity, numerical
stability, random-bit generation, circuit synthesis, or running-time claim
about Lean itself. A fixed dimension, geometry, tolerance or prescribed basis
is not a hidden tensor-dependent input. The original manuscript, the
remaining appendix and the publication license of third-party software each
retain their own scope.
