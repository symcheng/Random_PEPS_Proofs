import PEPSProofs.BornSparseSampling
import PEPSProofs.CircuitBias
import PEPSProofs.CircuitCapacity
import PEPSProofs.CircuitDensePair
import PEPSProofs.CircuitRotatedSamplers
import PEPSProofs.CircuitStripArithmetic
import PEPSProofs.GaugeGroupingUnitaryTheorem
import PEPSProofs.TorusContourReduction
import PEPSProofs.TorusNativeTheorem

/-! Statement regression tests for the v1.0 arithmetic and grouping claims.
Each example checks an independently specified type against the imported
declaration. The definitions here are private to the audit. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace PEPSProofs.Release

open Circuit FrontierFive ReadoutBorn TorusArithmetic

variable {L D p m : ℕ}

section Certificates

-- Pin the input wires and the link between each counter and all its output wires.
variable {Ω : Type} (Γ : Set (Wire Ω))

example : nativeRows (L := L) (D := D) (p := p) = {f | ∃ v s i, f = fun T ↦ T v s i} := by
  rfl

example [NeZero L] [Fact (1 < L)] :
    rows (L := L) (D := D) (p := p) = {f | ∃ v s i, f = fun T ↦ T v s i} := by
  rfl

example (E : Ω → Arithmetic ℝ) : RealEval Γ E ↔
    ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧ Builds Γ k {fun x ↦ ((E x).run.1 : ℂ)} := by
  rfl

example [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (E : SquareTorusRows L D p → Arithmetic ℝ) :
    NormEval E ↔ (∃ (r : ℕ) (hr : 0 < r), E = fun T ↦ torusPrefixArithmetic T hr) ∧
      RealEval rows E := by
  rfl

example (E : Ω → Arithmetic (ℝ × ℝ)) : PairEval Γ E ↔
    ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧
      Builds Γ k {fun x ↦ ((E x).run.1.1 : ℂ), fun x ↦ ((E x).run.1.2 : ℂ)} := by
  rfl

example (E : Ω → Arithmetic FiveObservableOutputs) : ObservablesEval Γ E ↔
    ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧ Builds Γ k
      {fun x ↦ ((E x).run.1.bornProbability : ℂ), fun x ↦ ((E x).run.1.projectedNorm : ℂ),
       fun x ↦ ((E x).run.1.expectation : ℂ), fun x ↦ ((E x).run.1.connectedCorrelation : ℂ)} := by
  rfl

example (E : Ω → Arithmetic (Vector ℝ p)) : VectorEval Γ E ↔
    ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧
      Builds Γ k (Set.range (fun a : Fin p ↦ fun x ↦ ((E x).run.1[a.val] : ℂ))) := by
  rfl

example [NeZero p] {R : Type} (post : (Fin m → Fin p) → R)
    (E : Ω → (Fin m → unitInterval) → Arithmetic R) : SamplingEval Γ post E ↔
    ∃ (k : ℕ) (Δ : Set (Wire Ω)) (K : Ω → Circuit.Kernel p),
      Builds Γ k Δ ∧ (∀ t < m, ∀ h, VectorEval (Γ ∪ Δ) (fun x ↦ K x t h)) ∧
      ∀ x u, (E x u).run =
        (post (branch (K x) m u).1, Multiplicative.ofAdd (k + (branch (K x) m u).2)) := by
  rfl

example (E : Ω → Arithmetic ℝ) (c : ℕ) : LogEval Γ E c ↔
    ∃ (k : ℕ) (g : Ω → ℝ), (∀ x, (E x).run.2.toAdd = k + 5) ∧ RealCost Γ k g ∧
      ∀ x, (E x).run.1 = Real.log (g x) - (c : ℝ) * Real.log 2 / 2 := by
  rfl

example (k : ℕ) (g : Ω → ℝ) : RealCost Γ k g ↔ Builds Γ k {fun x ↦ (g x : ℂ)} := by
  rfl

-- Negative controls exclude a free oracle, undercounted simultaneous outputs
-- and transcripts with fewer comparisons than draws.
example [NeZero L] [Fact (1 < L)] (hD : D ≠ 0) (hp : p ≠ 0) :
    ¬ RealEval rows (fun T : SquareTorusRows L D p ↦
      WriterT.mk (graphSquaredNorm T, Multiplicative.ofAdd 0)) := by
  exact reject_zero_norm hD hp

example : ¬ PairEval {fun x : ℝ ↦ (x : ℂ)}
    (fun x ↦ WriterT.mk ((x + 1, x + 2), Multiplicative.ofAdd 1)) := by
  exact reject_one_gate_pair

example [NeZero p] {R : Type} (post : (Fin m → Fin p) → R)
    (E : Ω → (Fin m → unitInterval) → Arithmetic R) (h : SamplingEval Γ post E) :
    ∀ x u, m ≤ (E x u).run.2.toAdd := by
  exact h.minimum

-- A leading zero cannot be selected. The endpoint still pays for
-- both failed comparisons and both subtractions before the fallback.
example : scan 2 ![0, 1] 0 = (some 1, 3) := by
  norm_num [scan, Fin.succ]

example : scan 2 ![0, 1] 1 = (none, 4) := by
  norm_num [scan, Fin.succ]

end Certificates

section Algorithms

-- thm:A, bias:thm:constant, thm:striplog and the measurement algorithms.
open StripLog

variable [NeZero L] {r : ℕ}

example (hD : D ≠ 0) (hr : 0 < r) : RealEval (nativeRows (L := L) (D := D) (p := p))
    (fun A ↦ nativePrefixArithmetic A hr) := by
  exact nativePrefix hD hr

example [NeZero p] (hD : D ≠ 0) (hp : 2 ≤ p) (e : Fin m ↪ TorusVertex L L) :
    SamplingEval (p := p) (m := m) (nativeRows (D := D)) id
      (fun A ↦ countedNativeSmallTorusTranscript A e) := by
  exact smallSampler hD hp e

variable [Fact (1 < L)] [Fact (2 < L)]

example (C : ℕ) (ε η : ℝ) :
    RealEval (nativeRows (L := L) (D := 2) (p := 2)) (BiasConstant.algorithm C ε η) := by
  exact Circuit.bias C ε η

example : LogEval rows (evaluateLogNorm (L := L)) (separatorSites L (logarithmicWidth L)).card := by
  exact stripLogEval

example :
    let N := L * L
    ∃ E : SquareTorusRows L 2 2 → ℝ, RealCost rows (2506 * N ^ 9) E ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        (gaussianGraphLaw (torusGraph L L) 2 2).real {x |
          |E (gaussianGraphRows x) - Real.log (graphSquaredNorm (gaussianGraphRows x))| / (N : ℝ) >
            2 / Real.log (N : ℝ) + Real.log (8 / η) / (N : ℝ)} ≤ η := by
  exact stripArithmetic

variable [NeZero p] (hD : D ≠ 0) (e : Fin m ↪ TorusVertex L L)
include hD

example (c : Cut (torusGraph L L)) (φ : c.removed → Fin p → ℂ) (hr : 0 < r) :
    PairEval (rows (D := D)) (fun A ↦ denseBathNormApproxArithmetic c A φ hr) := by
  exact densePair hD c φ hr

example (r : ℕ) : SamplingEval (p := p) (m := m) (rows (D := D)) id
    (fun A ↦ countedSharpSparseTranscript A e r) := by
  exact sparseSampler hD e r

example (hr : 0 < r) : SamplingEval (p := p) (m := m) (rows (D := D)) id
    (fun A ↦ countedDenseBathTranscript A e hr) := by
  exact denseSampler hD e hr

example (r : ℕ) : SamplingEval (p := p) (m := m) (rows (D := D)) id
    (fun A ↦ countedCheckerboardTranscript A e r) := by
  exact checkerSampler hD e r

example (W : TorusVertex L L → Matrix.unitaryGroup (Fin p) ℂ) (hr : 0 < r) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedDenseBathTranscriptInBasis W A e hr) := by
  exact denseBasisSampler hD e W hr

example (b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p))) (r : ℕ) :
    SamplingEval (p := p) (m := m) (rows (D := D)) id
      (fun A ↦ countedCheckerboardTranscriptInBasis b A e r) := by
  exact checkerBasisSampler hD e b r

example {color : Set (TorusVertex L L)} (Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color)
    (r : ℕ) : SamplingEval (m := m) (rows (D := D)) (SequentialSampling.stoppedRecord Q.stop)
      (fun A ↦ Q.countedRun A r) := by
  exact adaptiveSampler Q hD r

end Algorithms

section Estimators

-- Each of the thirteen existential conclusions is checked at its own export.
-- The same E must provide the circuit, the worst-case bound and the accuracy.
variable [NeZero L] {C β ε η : ℝ}
  (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1)

include hε hε₁ hη hη₁ in
example (hD : 2 ≤ D) (hp : 2 ≤ p) (hC : 0 < C) (hβ : 0 < β)
    (h : NativeActualPrefixLocality L D p C β) :
    let N := L * L
    let K := ((p : ℝ) / (p - 1)) * C
    let E := fun A : NativeTorusRows L D p ↦ nativePrefixArithmetic A (prefixRadius_pos N K β ε η)
    RealEval nativeRows E ∧
      (∀ A, ((E A).run.2.toAdd : ℝ) ≤
        nativePrefixPrefactor D p K β * N * ((N : ℝ) / (ε * η)) ^ (64 * Real.log D / β)) ∧
      (nativeTorusLaw L D p).real {x |
        let A := nativeTorusGaussianRows x
        |(E A).run.1 - nativeTorusSquaredNorm A| > ε * nativeTorusSquaredNorm A} ≤ η := by
  exact thmA hD hp hC hβ hε hε₁ hη hη₁ h

variable [Fact (1 < L)] [Fact (2 < L)]

private def Estimate (L D p : ℕ) [NeZero L] [Fact (1 < L)] {R : Type}
    (cert : (SquareTorusRows L D p → Arithmetic R) → Prop) (cap η : ℝ)
    (bad : SquareTorusRows L D p → R → Prop) : Prop :=
  ∃ E, cert E ∧ (∀ A, ((E A).run.2.toAdd : ℝ) ≤ cap) ∧
    (gaussianGraphLaw (torusGraph L L) D p).real {x |
      bad (gaussianGraphRows x) (E (gaussianGraphRows x)).run.1} ≤ η

private def NormSpec (L D p : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (cap ε η : ℝ) :=
  Estimate L D p NormEval cap η fun T z ↦ |z - graphSquaredNorm T| > ε * graphSquaredNorm T

-- fd:thm:toruscontours retains a single exponent across all L and tolerances.
example (hD : 5 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (_hn : 3 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      letI : Fact (1 < n) := ⟨by omega⟩
      letI : Fact (2 < n) := ⟨by omega⟩
      ∀ {δ α : ℝ}, 0 < δ → δ < 1 → 0 < α → α < 1 →
        Estimate n D 2 NormEval ((n * n : ℕ) * (((n * n : ℕ) : ℝ) / (δ * α)) ^ c) α
          (fun T z ↦ δ < |z / graphSquaredNorm T - 1|) := by
  exact torusContour_relativeNorm D hD

-- fd:thm:fullfrontier provides the structure whose norm field is checked below.
example (hdim : (D = 2 ∧ 4 ≤ p) ∨ (3 ≤ D ∧ D ≤ 5 ∧ 3 ≤ p)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n : ℕ) (_hn : 3 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      letI : Fact (1 < n) := ⟨by omega⟩
      letI : Fact (2 < n) := ⟨by omega⟩
      FullFrontierGuarantees n D p K c := by
  exact fullFrontier D p hdim

include hε hε₁ hη hη₁

example (hD : 2 ≤ D) (hp : 2 ≤ p) (hC : 0 < C) (hβ : 0 < β)
    (h : TorusActualPrefixLocality L D p C β) :
    let K := ((p : ℝ) / (p - 1)) * C
    let a := 64 * Real.log D / β
    NormSpec L D p (((6 * p + 27) * (D : ℝ) ^ 64 * prefixRadiusFactor K β ^ a) *
      (L * L : ℕ) * (((L * L : ℕ) : ℝ) / (ε * η)) ^ a) ε η := by
  exact thmA_regular_torus hD hp hC hβ hε hε₁ hη hη₁ h

example (hp : 2 ≤ p) (hC : 0 < C) (hβ : 0 < β) (hc : (torusGraph L L).Connected)
    (h : FiveFullSingleSiteDecay L p C β) :
    NormSpec L 5 p (uniformNormCostBound (L * L) 5 p C β ε η) ε η := by
  exact fiveFull_norm_of_singleSite hp hC hβ hε hε₁ hη hη₁ hc h

example (hD : 2 ≤ D) (hp : 2 ≤ p) (hm : 1 ≤ m) (hC : 0 < C) (hβ : 0 < β)
    (h : FixedExteriorDecay (torusGraph L L) D p m C β) :
    NormSpec L D p (uniformNormCostBound (L * L) D p C β ε η) ε η := by
  exact norm_of_exteriorDecay hD hp hm hC hβ hε hε₁ hη hη₁ h

example (h : FullFrontierGuarantees L D p C β) :
    Estimate L D p NormEval (fullFrontierNormCostBound (L * L) D p β ε η) η
      (fun T z ↦ |z / graphSquaredNorm T - 1| > ε) := by
  exact h.norm hε hε₁ hη hη₁

variable [NeZero p]

example (hL : 3 ≤ L) (hp : 2 ≤ p) : NormSpec L 5 p (fiveTorusNormCostBound (L * L) p ε η) ε η := by
  exact (fiveFullTorus L p hL hp).norm hε hε₁ hη hη₁

-- The two relative errors in part (i) of ext:thm:fullobservables.
variable (X : Finset (TorusVertex L L)) (hm : X.card ≤ m) (φ : X → Fin p → ℂ)
  (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1)

private def PairError (ε : ℝ) (T : SquareTorusRows L D p) (z : ℝ × ℝ) : Prop :=
  let ψ := (exteriorCut (torusGraph L L) X).cutWavefunction T
  let n := projectedStateNorm ψ φ
  let q := n / observableStateNorm ψ
  |z.1 - q| > ε * q ∨ |z.2 - n| > ε * n

include hm hφ

example (hp : 1 < p) (hD : 2 ≤ D) (hm' : 1 ≤ m) (hC : 0 < C) (hβ : 0 < β)
    (h : FixedExteriorDecay (torusGraph L L) D p m C β) :
    let N := L * L
    let cap := torusProjectorCostBound N D p m (2 * fixedReadoutConstant D p m C) (β / 4)
      (ε / 3) (η / 2) + uniformNormCostBound N D p C β (ε / 3) (η / 2) + 1
    Estimate L D p (PairEval rows) cap η (PairError X φ ε) := by
  exact projectedNorm_of_exteriorDecay hp hD hm' hC hβ h X hm φ hφ hε hε₁ hη hη₁

example (hp : 1 < p) (h : FiveFullLocalSectorEstimates L p) :
    let N := L * L
    let base := 6 * (N : ℝ) / (ε * η)
    let a := 16 * m
    let b := 24 * m + 8
    let βq := 2 * (1 / 400 : ℝ)
    let u := 2 * a * Real.log 5 / βq
    let v := 64 * Real.log 5 / fiveFrontierDecayExponent
    let Cq := (3 * p * m + 6 * p + 21) * (5 : ℝ) ^ (a + b) *
      prefixRadiusFactor (2 * fiveFixedReadoutConstant p m) βq ^ u
    let Cz := (6 * p + 27) * (5 : ℝ) ^ (64 : ℕ) *
      prefixRadiusFactor (((p : ℝ) / (p - 1)) * fiveFrontierDecayConstant) fiveFrontierDecayExponent ^ v
    Estimate L 5 p (PairEval rows) (Cq * base ^ u + Cz * N * base ^ (2 * v) + 1) η
      (PairError X φ ε) := by
  exact fiveFull_projectedNorm_of_localSectorBounds hp h X hm φ hφ hε hε₁ hη hη₁

-- The intermediate statements estimate real parts. The final statements for
-- Hermitian operators use the full complex expectations and correlations.
variable (O : Matrix (X → Fin p) (X → Fin p) ℂ) (i j : TorusVertex L L) (hij : i ≠ j)
  (A B : Matrix (Fin p) (Fin p) ℂ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)

private def RealErrors (ε : ℝ) (T : SquareTorusRows L D p) (z : FiveObservableOutputs) : Prop :=
  PairError X φ ε T (z.bornProbability, z.projectedNorm) ∨
    |z.expectation - torusObservableExpectation X O T| > ε * ‖O‖ ∨
    |z.connectedCorrelation - torusConnectedCorrelation i j hij A B T| > ε

private def HermitianErrors (ε : ℝ) (T : SquareTorusRows L D p) (z : FiveObservableOutputs) : Prop :=
  let ψ := fun Y ↦ (exteriorCut (torusGraph L L) Y).cutWavefunction T
  let corr := normalizedObservableExpectation (ψ {i, j}) (pairProductObservable i j hij A B) -
    normalizedObservableExpectation (ψ {i}) (singletonObservable i A) *
      normalizedObservableExpectation (ψ {j}) (singletonObservable j B)
  PairError X φ ε T (z.bornProbability, z.projectedNorm) ∨
    ‖(z.expectation : ℂ) - normalizedObservableExpectation (ψ X) O‖ > ε * ‖O‖ ∨
    ‖(z.connectedCorrelation : ℂ) - corr‖ > ε

include hA hB

example (hp : 1 < p) (h : FiveFullLocalSectorEstimates L p) :
    Estimate L 5 p (ObservablesEval rows) (fiveFullObservablesCostBound (L * L) p m ε η) η
      (RealErrors X φ O i j hij A B ε) := by
  exact fiveFull_observables_of_localSectorBounds hp h X hm φ hφ O i j hij A B hA hB hε hε₁ hη hη₁

example (hL : 3 ≤ L) (hp : 2 ≤ p) :
    Estimate L 5 p (ObservablesEval rows) (fiveFullObservablesCostBound (L * L) p m ε η) η
      (RealErrors X φ O i j hij A B ε) := by
  exact (fiveFullTorus L p hL hp).observables X hm φ hφ O i j hij A B hA hB hε hε₁ hη hη₁

example (hp : 1 < p) (hD : 2 ≤ D) (hC : 0 < C) (hβ : 0 < β)
    (h : FixedExteriorDecay (torusGraph L L) D p (max m 2) C β) :
    Estimate L D p (ObservablesEval rows) (uniformObservablesCostBound (L * L) D p m C β ε η) η
      (RealErrors X φ O i j hij A B ε) := by
  exact torusObservables_of_exteriorDecay hp hD hC hβ h X hm φ hφ O i j hij A B hA hB hε hε₁ hη hη₁

variable (hO : O.IsHermitian) (hA' : A.IsHermitian) (hB' : B.IsHermitian) (hm' : 1 ≤ m)
include hO hA' hB' hm'

example (hp : 2 ≤ p) (hD : 2 ≤ D) (hC : 0 < C) (hβ : 0 < β)
    (h : FixedExteriorDecay (torusGraph L L) D p (max m 2) C β) :
    Estimate L D p (ObservablesEval rows) (uniformObservablesCostBound (L * L) D p m C β ε η) η
      (HermitianErrors X φ O i j hij A B ε) := by
  exact fullObservables_of_exteriorDecay hp hD hm' hC hβ h X hm φ hφ O hO i j hij A B
    hA' hB' hA hB hε hε₁ hη hη₁

example (hL : 3 ≤ L) (hdim : (p = 2 ∧ 5 ≤ D) ∨ (p = 3 ∧ 3 ≤ D) ∨ (4 ≤ p ∧ 2 ≤ D)) :
    Estimate L D p (ObservablesEval rows) (uniformObservablesCostBound (L * L) D p m
      (fullExteriorConstant D (max m 2)) (fullExteriorExponent D) ε η) η
      (HermitianErrors X φ O i j hij A B ε) := by
  exact fullObservables hL hdim hm' X hm φ hφ O hO i j hij A B hA' hB' hA hB hε hε₁ hη hη₁

end Estimators

section Sampling

-- ext:thm:sampler. Even when the law only holds almost surely, the bound
-- on the actual transcript counter must hold for every tensor and seed.
variable [NeZero L] [NeZero p]

example [Fact (1 < L)] [Fact (2 < L)] (e : Fin 0 ↪ TorusVertex L L) (hD : 0 < D) :
    ∀ (A : SquareTorusRows L D p) (u : Fin 0 → unitInterval),
      (countedSharpSparseTranscript A e 0 u).run.2.toAdd = 0 := by
  exact (bornSparseSampling_empty (p := p) e hD).2

private def SampleBound (L D p k : ℕ) (C θ ε η : ℝ) : ℝ :=
  let a := 64 * Real.log D / (-Real.log θ)
  let M : ℝ := ((k * p * (L * L) : ℕ) : ℝ)
  (6 * (p : ℝ) + 26) * (24 * C / (1 - θ) ^ 2) ^ a * M * (M / (ε * η)) ^ (2 * a)

variable {k r : ℕ} (hk : 0 < k) (e : Fin k ↪ TorusVertex L L) (hD : 0 < D) (hp : 1 < p)
  {s t ε η : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
  (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1)
  (hc : bornTiltOrdinaryCost D p s < ⊤)
  (hperc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
    (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1)
include hk hD hp hs hs₁ ht hε hε₁ hη hη₁ hc hperc

example (hL : L ≤ 2) :
    let C := bornTiltCrossRatioLogConstant D p r s t
    let θ := bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)
    ∀ (A : NativeTorusRows L D p) (u : Fin k → unitInterval),
      ((countedNativeSmallTorusTranscript A e u).run.2.toAdd : ℝ) ≤ SampleBound L D p k C θ ε η := by
  exact (bornSparseSampling_smallTorus hk e hL hD hp hs hs₁ ht hε hε₁ hη hη₁ hc hperc).2.2.2.2

example [Fact (1 < L)] [Fact (2 < L)] (hr : 2 ≤ r)
    (hsep : ∀ i j : Fin k, i ≠ j → r ≤ (torusGraph L L).dist (e i) (e j))
    (hc' : bornTiltSkippedCost D p s < ⊤) (hc₁ : bornTiltSharpCost D p s < ⊤) :
    let C := bornTiltCrossRatioLogConstant D p r s t
    let θ := bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)
    let radius := sharpSparseSamplingRadius L p k C θ ε η
    ∀ (A : SquareTorusRows L D p) (u : Fin k → unitInterval),
      ((countedSharpSparseTranscript A e radius u).run.2.toAdd : ℝ) ≤ SampleBound L D p k C θ ε η := by
  exact (bornSparseSampling hk e hD hp hr hsep hs hs₁ ht hε hε₁ hη hη₁ hc hc' hc₁ hperc).2.2.2.2

end Sampling

section Grouping

-- thm:gaugegrouping. Positivity, growth and the tail bound use the same g.
open GaugeGrouping QICLean.ComplexGaussian Filter
open scoped Topology

variable (hp : 2 ≤ p) (hD : 2 ≤ D) (B : ℕ → ℕ) (hB : ∀ n, 1 ≤ B n)
  (hs : Tendsto (fun n : ℕ ↦ (B n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0))
include hp hD hB hs

example :
    ∃ g : ℕ → ℝ, (∀ᶠ n in atTop, 0 < g n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1) ∧
      ∃ L₀ : ℕ, ∀ n ≥ L₀, ∀ [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (Labels : Type*),
        1 - Real.exp (-(g (n ^ 2)) / 4) ≤ (law (TorusVertex n n × TorusEntry p D)).real
          (torusLargeSignEvent Labels (B (n ^ 2)) ((2 : ℝ) ^ (-(g (n ^ 2)))))ᶜ := by
  exact torusGaugeGrouping_growing p D hp hD B hB hs

example :
    ∃ g : ℕ → ℝ, (∀ᶠ n in atTop, 0 < g n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1) ∧
      ∃ L₀ : ℕ, ∀ n ≥ L₀, ∀ [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (Labels : Type*),
        1 - Real.exp (-(g (n ^ 2)) / 4) ≤ (law (TorusVertex n n × TorusEntry p D)).real
          {x | torusUnitarySignSup Labels (B (n ^ 2)) x ≤ (2 : ℝ) ^ (-(g (n ^ 2)))} := by
  exact torusUnitaryGrouping_growing p D hp hD B hB hs

end Grouping

end PEPSProofs.Release
