import PEPSProofs.FiveFullCorrelation
import PEPSProofs.FixedObservableUniformObservable

/-! Counted connected correlations on the same Gaussian input at arbitrary bond dimension. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.FrontierFive

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- Compute all three expectation estimates on the original draw. The
two-site input matrix and the final multiply and subtract are charged. -/
noncomputable def torusCorrelationEstimate (KLog βLog : ℝ) (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (ε η : ℝ) (T : SquareTorusRows L D p) : Arithmetic ℝ := do
  let I := ({i, j} : Finset (TorusVertex L L)) → Fin p
  let C ← TorusArithmetic.materialize fun q : I × I ↦
    WriterT.mk (pairProductObservable i j hij A B q.1 q.2, Multiplicative.ofAdd 1)
  let a ← torusObservableEstimate KLog βLog {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3) T
  let b ← torusObservableEstimate KLog βLog {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3) T
  let c ← torusObservableEstimate KLog βLog {i, j} (m := 2) (Matrix.of fun v w ↦ C (v, w)) (ε / 4) (η / 3) T
  WriterT.mk (c - a * b, Multiplicative.ofAdd 2)

theorem torusCorrelationEstimate_run (KLog βLog : ℝ) (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (ε η : ℝ) (T : SquareTorusRows L D p) :
    let a := (torusObservableEstimate KLog βLog {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3) T).run
    let b := (torusObservableEstimate KLog βLog {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3) T).run
    let c := (torusObservableEstimate KLog βLog {i, j} (m := 2) (pairProductObservable i j hij A B) (ε / 4) (η / 3) T).run
    (torusCorrelationEstimate KLog βLog i j hij A B ε η T).run =
      (c.1 - a.1 * b.1, Multiplicative.ofAdd (p ^ 4 + a.2.toAdd + b.2.toAdd + c.2.toAdd + 2)) := by
  classical
  intro a b c
  let I := ({i, j} : Finset (TorusVertex L L)) → Fin p
  let C := pairProductObservable i j hij A B
  have hMat := TorusArithmetic.run_materialize
    (fun q : I × I ↦ WriterT.mk (C q.1 q.2, Multiplicative.ofAdd 1))
    (fun q : I × I ↦ C q.1 q.2) (k := 1) (fun _ ↦ rfl)
  have hCard : Fintype.card (I × I) = p ^ 4 := by
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_pair hij]
    ring
  have hC : (Matrix.of fun v w ↦ C v w) = C := rfl
  unfold torusCorrelationEstimate
  dsimp only
  rw [run_bind, hMat, hCard, hC]
  simp only [run_bind, WriterT.run_mk, a, b, c, C]
  apply Prod.ext
  · rfl
  · change p ^ 4 * 1 + (a.2.toAdd + (b.2.toAdd + (c.2.toAdd + 2))) =
      p ^ 4 + a.2.toAdd + b.2.toAdd + c.2.toAdd + 2
    omega

/-- The real normalized expectation of a fixed observable on a torus cut. -/
noncomputable def torusObservableExpectation (X : Finset (TorusVertex L L))
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (T : SquareTorusRows L D p) : ℝ :=
  (normalizedObservableExpectation ((exteriorCut (torusGraph L L) X).cutWavefunction T) O).re

/-- The exact connected correlation for one operator at each of two sites. -/
noncomputable def torusConnectedCorrelation (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (T : SquareTorusRows L D p) : ℝ :=
  torusObservableExpectation {i, j} (pairProductObservable i j hij A B) T -
    torusObservableExpectation {i} (singletonObservable i A) T *
      torusObservableExpectation {j} (singletonObservable j B) T

omit [Fact (2 < L)] [NeZero p] in
theorem torusConnectedCorrelation_ofReal (i j : TorusVertex L L) (hij : i ≠ j)
    {A B : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (T : SquareTorusRows L D p) :
    (torusConnectedCorrelation i j hij A B T : ℂ) =
      normalizedObservableExpectation ((exteriorCut (torusGraph L L) {i, j}).cutWavefunction T)
        (pairProductObservable i j hij A B) -
      normalizedObservableExpectation ((exteriorCut (torusGraph L L) {i}).cutWavefunction T)
        (singletonObservable i A) *
      normalizedObservableExpectation ((exteriorCut (torusGraph L L) {j}).cutWavefunction T)
        (singletonObservable j B) := by
  unfold torusConnectedCorrelation torusObservableExpectation
  rw [Complex.ofReal_sub, Complex.ofReal_mul]
  exact congrArg₂ (· - ·)
    (normalizedObservableExpectation_ofReal_re ((exteriorCut (torusGraph L L) {i, j}).cutWavefunction T)
      (pairProductObservable_isHermitian i j hij hA hB))
    (congrArg₂ (· * ·)
      (normalizedObservableExpectation_ofReal_re ((exteriorCut (torusGraph L L) {i}).cutWavefunction T)
        (singletonObservable_isHermitian i hA))
      (normalizedObservableExpectation_ofReal_re ((exteriorCut (torusGraph L L) {j}).cutWavefunction T)
        (singletonObservable_isHermitian j hB)))

private theorem torusObservableEstimate_unit_probability (hp : 1 < p) (hD : D ≠ 0)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) (hlocal : FixedExteriorDecay (torusGraph L L) D p 2 C β)
    (X : Finset (TorusVertex L L)) (hm : X.card ≤ 2)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (hO : ‖O‖ ≤ 1) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    let KLog := 2 * fixedReadoutConstant D p 2 C
    let βLog := β / 4
    (gaussianGraphLaw (torusGraph L L) D p).real {x |
      |(torusObservableEstimate KLog βLog X (m := 2) O ε η (gaussianGraphRows x)).run.1 -
        torusObservableExpectation X O (gaussianGraphRows x)| > ε} ≤ η := by
  intro KLog βLog
  refine (measureReal_mono ?_).trans (torusObservableEstimate_probability hp hD hC hβ hlocal X hm O hε hη)
  intro x hx
  exact (mul_le_of_le_one_right hε.le hO).trans_lt hx

set_option maxHeartbeats 1200000 in
/-- The counted approximation of a connected correlation is additively
accurate with failure probability at most η, with no distance constraint. -/
theorem torusCorrelationEstimate_probability (hp : 1 < p) (hD : D ≠ 0)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) (hlocal : FixedExteriorDecay (torusGraph L L) D p 2 C β)
    (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    let KLog := 2 * fixedReadoutConstant D p 2 C
    let βLog := β / 4
    (gaussianGraphLaw (torusGraph L L) D p).real {x |
      |(torusCorrelationEstimate KLog βLog i j hij A B ε η (gaussianGraphRows x)).run.1 -
        torusConnectedCorrelation i j hij A B (gaussianGraphRows x)| > ε} ≤ η := by
  intro KLog βLog
  let μ := gaussianGraphLaw (torusGraph L L) D p
  let S := gaussianGraphSamples (torusGraph L L) D p
  let a (x : S) := torusObservableExpectation {i} (singletonObservable i A) (gaussianGraphRows x)
  let b (x : S) := torusObservableExpectation {j} (singletonObservable j B) (gaussianGraphRows x)
  let c (x : S) := torusObservableExpectation {i, j} (pairProductObservable i j hij A B) (gaussianGraphRows x)
  let aEst (x : S) := (torusObservableEstimate KLog βLog {i} (m := 2) (singletonObservable i A)
    (ε / 4) (η / 3) (gaussianGraphRows x)).run.1
  let bEst (x : S) := (torusObservableEstimate KLog βLog {j} (m := 2) (singletonObservable j B)
    (ε / 4) (η / 3) (gaussianGraphRows x)).run.1
  let cEst (x : S) := (torusObservableEstimate KLog βLog {i, j} (m := 2) (pairProductObservable i j hij A B)
    (ε / 4) (η / 3) (gaussianGraphRows x)).run.1
  let Ba := {x | |aEst x - a x| > ε / 4}
  let Bb := {x | |bEst x - b x| > ε / 4}
  let Bc := {x | |cEst x - c x| > ε / 4}
  have hε' : 0 < ε / 4 := by positivity
  have hη' : 0 < η / 3 := by positivity
  have hAn : ‖singletonObservable i A‖ ≤ 1 := (singletonObservable_norm i A).trans_le hA
  have hBn : ‖singletonObservable j B‖ ≤ 1 := (singletonObservable_norm j B).trans_le hB
  have hCn : ‖pairProductObservable i j hij A B‖ ≤ 1 :=
    (pairProductObservable_norm_le i j hij A B).trans
      (by simpa using mul_le_mul hA hB (norm_nonneg B) (zero_le_one : (0 : ℝ) ≤ 1))
  have ha : μ.real Ba ≤ η / 3 :=
    torusObservableEstimate_unit_probability hp hD hC hβ hlocal {i} (by simp) _ hAn hε' hη'
  have hb : μ.real Bb ≤ η / 3 :=
    torusObservableEstimate_unit_probability hp hD hC hβ hlocal {j} (by simp) _ hBn hε' hη'
  have hc : μ.real Bc ≤ η / 3 :=
    torusObservableEstimate_unit_probability hp hD hC hβ hlocal {i, j} (by simp [Finset.card_pair hij]) _ hCn hε' hη'
  refine (measureReal_mono (s₂ := Ba ∪ Bb ∪ Bc) ?_).trans ?_
  · intro x hx
    by_contra hout
    have haGood : |aEst x - a x| ≤ ε / 4 := le_of_not_gt fun h ↦ hout (Or.inl (Or.inl h))
    have hbGood : |bEst x - b x| ≤ ε / 4 := le_of_not_gt fun h ↦ hout (Or.inl (Or.inr h))
    have hcGood : |cEst x - c x| ≤ ε / 4 := le_of_not_gt fun h ↦ hout (Or.inr h)
    have habs : |a x| ≤ 1 := (abs_normalizedObservableExpectation_re_le_norm _ _).trans hAn
    have hbabs : |b x| ≤ 1 := (abs_normalizedObservableExpectation_re_le_norm _ _).trans hBn
    have herr := connectedCorrelation_additive_error habs hbabs hε.le hε1 haGood hbGood hcGood
    have hRun : (torusCorrelationEstimate KLog βLog i j hij A B ε η (gaussianGraphRows x)).run.1 =
        cEst x - aEst x * bEst x :=
      congrArg Prod.fst (torusCorrelationEstimate_run KLog βLog i j hij A B ε η (gaussianGraphRows x))
    change ε < |(torusCorrelationEstimate KLog βLog i j hij A B ε η (gaussianGraphRows x)).run.1 -
      (c x - a x * b x)| at hx
    rw [hRun] at hx
    exact (not_lt_of_ge herr) hx
  · calc
      μ.real (Ba ∪ Bb ∪ Bc) ≤ μ.real (Ba ∪ Bb) + μ.real Bc := measureReal_union_le _ _
      _ ≤ (μ.real Ba + μ.real Bb) + μ.real Bc := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (η / 3 + η / 3) + η / 3 := add_le_add (add_le_add ha hb) hc
      _ = η := by ring

/-- At most three bounded-support expectation costs, the two-site input
matrix, and the two operations for the final correlation. -/
theorem torusCorrelationEstimate_count (hD : 2 ≤ D) {KLog βLog : ℝ} (hKLog : 0 < KLog)
    (hβLog : 0 < βLog) (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (T : SquareTorusRows L D p) :
    ((torusCorrelationEstimate KLog βLog i j hij A B ε η T).run.2.toAdd : ℝ) ≤
      (p : ℝ) ^ 4 + 3 * torusObservableCostBound (Fintype.card (TorusVertex L L)) D p 2 KLog βLog (ε / 4) (η / 3) + 2 := by
  have hε' : 0 < ε / 4 := by positivity
  have hε'1 : ε / 4 ≤ 1 := by linarith
  have hη' : 0 < η / 3 := by positivity
  have hη'1 : η / 3 ≤ 1 := by linarith
  have ha := torusObservableEstimate_count hD hKLog hβLog {i} (m := 2) (by simp) (singletonObservable i A) hε' hε'1 hη' hη'1 T
  have hb := torusObservableEstimate_count hD hKLog hβLog {j} (m := 2) (by simp) (singletonObservable j B) hε' hε'1 hη' hη'1 T
  have hc := torusObservableEstimate_count hD hKLog hβLog {i, j} (m := 2) (by simp [Finset.card_pair hij])
    (pairProductObservable i j hij A B) hε' hε'1 hη' hη'1 T
  have hRun := torusCorrelationEstimate_run KLog βLog i j hij A B ε η T
  dsimp only at hRun
  rw [hRun]
  change ((p ^ 4 +
      (torusObservableEstimate KLog βLog {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3) T).run.2.toAdd +
      (torusObservableEstimate KLog βLog {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3) T).run.2.toAdd +
      (torusObservableEstimate KLog βLog {i, j} (m := 2) (pairProductObservable i j hij A B)
        (ε / 4) (η / 3) T).run.2.toAdd + 2 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

end PEPSProofs.FrontierFive
