import PEPSProofs.FiveFullObservables
import PEPSProofs.FixedObservableUniformCorrelation
import PEPSProofs.FixedObservableUniformProjectedNorm

/-! A single estimator for all outputs in `ext:thm:fullobservables` given
same-draw decay of the bounded-support exterior states. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.FrontierFive

noncomputable def uniformObservablesCostBound (N D p m : ℕ) (C β ε η : ℝ) : ℝ :=
  let M := max m 2
  let δ := η / 3
  let KLog := 2 * fixedReadoutConstant D p M C
  let KCorr := 2 * fixedReadoutConstant D p 2 C
  let βLog := β / 4
  (torusProjectorCostBound N D p M KLog βLog (ε / 3) (δ / 2) +
    uniformNormCostBound N D p C β (ε / 3) (δ / 2) + 1) +
    torusObservableCostBound N D p M KLog βLog ε δ +
    ((p : ℝ) ^ 4 + 3 * torusObservableCostBound N D p 2 KCorr βLog (ε / 4) (δ / 3) + 2)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

set_option maxHeartbeats 1200000 in
/-- The bounded-support algorithm and its joint probability guarantee from a
single exterior decay hypothesis, at arbitrary bond and physical dimensions. -/
theorem torusObservables_of_exteriorDecay (hp : 1 < p) (hD : 2 ≤ D)
    {m : ℕ} {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p (max m 2) C β) (X : Finset (TorusVertex L L)) (hm : X.card ≤ m) (φ : X → Fin p → ℂ)
    (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1) :
    let c := exteriorCut (torusGraph L L) X
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let n := fun x ↦ projectedStateNorm (c.cutWavefunction (gaussianGraphRows x)) φ
    let q := fun x ↦ n x / observableStateNorm (c.cutWavefunction (gaussianGraphRows x))
    let e := fun x ↦ torusObservableExpectation X O (gaussianGraphRows x)
    let corr := fun x ↦ torusConnectedCorrelation i j hij A B (gaussianGraphRows x)
    ∃ evaluate : SquareTorusRows L D p → Arithmetic FiveObservableOutputs,
      Circuit.ObservablesEval Circuit.rows evaluate ∧
      (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ uniformObservablesCostBound (L * L) D p m C β ε η) ∧
      μ.real {x |
        let r := (evaluate (gaussianGraphRows x)).run.1
        (|r.bornProbability - q x| > ε * q x ∨ |r.projectedNorm - n x| > ε * n x) ∨
          |r.expectation - e x| > ε * ‖O‖ ∨ |r.connectedCorrelation - corr x| > ε} ≤ η := by
  intro cut μ n q e corr
  have hD' : D ≠ 0 := by omega
  let M := max m 2
  let KLog := 2 * fixedReadoutConstant D p M C
  let KCorr := 2 * fixedReadoutConstant D p 2 C
  let βLog := β / 4
  have hKLog : 0 < KLog := mul_pos (by norm_num) (fixedReadoutConstant_pos D p M hC)
  have hKCorr : 0 < KCorr := mul_pos (by norm_num) (fixedReadoutConstant_pos D p 2 hC)
  have hβLog : 0 < βLog := by dsimp only [βLog]; positivity
  have hm' : X.card ≤ M := hm.trans (le_max_left m 2)
  have hM : 1 ≤ M := (by decide : 1 ≤ 2).trans (le_max_right m 2)
  have hlocal₂ : FixedExteriorDecay (torusGraph L L) D p 2 C β :=
    hlocal.mono (le_max_right m 2)
  let δ := η / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  obtain ⟨projEval, hProjCircuit, hProjCount, hProjProb⟩ :=
    projectedNorm_of_exteriorDecay hp hD hM hC hβ hlocal X hm' φ hφ hε hε1 hδ hδ1
  let obsEval := torusObservableEstimate (D := D) KLog βLog X (m := M) O ε δ
  let corrEval := torusCorrelationEstimate (D := D) KCorr βLog i j hij A B ε δ
  let evaluate (T : SquareTorusRows L D p) :=
    fiveFullObservablesEstimate (projEval T) (obsEval T) (corrEval T)
  have hJoint := Circuit.joint hProjCircuit
    (Circuit.observable hD' KLog βLog X (m := M) O ε δ)
    (Circuit.correlation hD' KCorr βLog i j hij A B ε δ)
  refine ⟨evaluate, hJoint, ?_, ?_⟩
  · intro T
    have hObs := torusObservableEstimate_count hD hKLog hβLog X hm' O hε hε1.le hδ hδ1.le T
    have hCorr := torusCorrelationEstimate_count hD hKCorr hβLog i j hij A B hε hε1.le hδ hδ1.le T
    have hN : Fintype.card (TorusVertex L L) = L * L := by simp [TorusVertex]
    rw [hN] at hObs hCorr
    have hRun := fiveFullObservablesEstimate_run (projEval T) (obsEval T) (corrEval T)
    dsimp only at hRun
    simp only [evaluate, hRun]
    change (((projEval T).run.2.toAdd + (obsEval T).run.2.toAdd + (corrEval T).run.2.toAdd : ℕ) : ℝ) ≤ _
    push_cast
    exact add_le_add (add_le_add (hProjCount T) hObs) hCorr
  · let S := gaussianGraphSamples (torusGraph L L) D p
    let BP : Set S := {x |
      |(projEval (gaussianGraphRows x)).run.1.1 - q x| > ε * q x ∨
      |(projEval (gaussianGraphRows x)).run.1.2 - n x| > ε * n x}
    let BO : Set S := {x | |(obsEval (gaussianGraphRows x)).run.1 - e x| > ε * ‖O‖}
    let BC : Set S := {x | |(corrEval (gaussianGraphRows x)).run.1 - corr x| > ε}
    have hO : μ.real BO ≤ δ := torusObservableEstimate_probability hp hD' hC hβ hlocal X hm' O hε hδ
    have hC : μ.real BC ≤ δ := torusCorrelationEstimate_probability hp hD' hC hβ hlocal₂ i j hij A B hA hB hε hε1.le hδ
    refine (measureReal_mono (s₂ := BP ∪ (BO ∪ BC)) ?_).trans ?_
    · intro x hx
      have hRun := fiveFullObservablesEstimate_run
        (projEval (gaussianGraphRows x)) (obsEval (gaussianGraphRows x)) (corrEval (gaussianGraphRows x))
      dsimp only at hRun
      change (|(evaluate (gaussianGraphRows x)).run.1.bornProbability - q x| > ε * q x ∨
        |(evaluate (gaussianGraphRows x)).run.1.projectedNorm - n x| > ε * n x) ∨
        |(evaluate (gaussianGraphRows x)).run.1.expectation - e x| > ε * ‖O‖ ∨
        |(evaluate (gaussianGraphRows x)).run.1.connectedCorrelation - corr x| > ε at hx
      simp only [evaluate, hRun] at hx
      exact hx
    · calc
        μ.real (BP ∪ (BO ∪ BC)) ≤ μ.real BP + μ.real (BO ∪ BC) := measureReal_union_le _ _
        _ ≤ μ.real BP + (μ.real BO + μ.real BC) := add_le_add le_rfl (measureReal_union_le _ _)
        _ ≤ δ + (δ + δ) := add_le_add hProjProb (add_le_add hO hC)
        _ = η := by dsimp only [δ]; ring

/-- The three assertions of `ext:thm:fullobservables` in the manuscript's
Hermitian formulation, conditional on the same-draw exterior trace bound. -/
theorem fullObservables_of_exteriorDecay (hp : 2 ≤ p) (hD : 2 ≤ D)
    {m : ℕ} (_hmPos : 1 ≤ m) {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p (max m 2) C β)
    (X : Finset (TorusVertex L L)) (hm : X.card ≤ m) (φ : X → Fin p → ℂ)
    (hφ : ∀ v, ∑ s, Complex.normSq (φ v s) = 1) (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (hHermO : O.IsHermitian) (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (hHermA : A.IsHermitian) (hHermB : B.IsHermitian) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1) :
    let ψ := fun X (x : gaussianGraphSamples (torusGraph L L) D p) ↦
      (exteriorCut (torusGraph L L) X).cutWavefunction (gaussianGraphRows x)
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let n := fun x ↦ projectedStateNorm (ψ X x) φ
    let q := fun x ↦ n x / observableStateNorm (ψ X x)
    let e := fun x ↦ normalizedObservableExpectation (ψ X x) O
    let corr := fun x ↦ normalizedObservableExpectation (ψ {i, j} x) (pairProductObservable i j hij A B) -
      normalizedObservableExpectation (ψ {i} x) (singletonObservable i A) *
        normalizedObservableExpectation (ψ {j} x) (singletonObservable j B)
    ∃ evaluate : SquareTorusRows L D p → Arithmetic FiveObservableOutputs,
      Circuit.ObservablesEval Circuit.rows evaluate ∧
      (∀ T, ((evaluate T).run.2.toAdd : ℝ) ≤ uniformObservablesCostBound (L * L) D p m C β ε η) ∧
      μ.real {x |
        let r := (evaluate (gaussianGraphRows x)).run.1
        (|r.bornProbability - q x| > ε * q x ∨ |r.projectedNorm - n x| > ε * n x) ∨
          ‖(r.expectation : ℂ) - e x‖ > ε * ‖O‖ ∨ ‖(r.connectedCorrelation : ℂ) - corr x‖ > ε} ≤ η := by
  intro ψ μ n q e corr
  obtain ⟨evaluate, hcircuit, hcount, hprob⟩ :=
    torusObservables_of_exteriorDecay (by omega : 1 < p) hD hC hβ hlocal X hm φ hφ O i j hij
      A B hA hB hε hε1 hη hη1
  refine ⟨evaluate, hcircuit, hcount, ?_⟩
  have he (x : gaussianGraphSamples (torusGraph L L) D p) :
      (torusObservableExpectation X O (gaussianGraphRows x) : ℂ) = e x :=
    normalizedObservableExpectation_ofReal_re (ψ X x) hHermO
  have hc (x : gaussianGraphSamples (torusGraph L L) D p) :
      (torusConnectedCorrelation i j hij A B (gaussianGraphRows x) : ℂ) = corr x :=
    torusConnectedCorrelation_ofReal i j hij hHermA hHermB (gaussianGraphRows x)
  simp_rw [← he, ← hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hprob

end PEPSProofs.FrontierFive
