import PEPSProofs.FiveFullObservable
import QICLean.Analysis.KroneckerOperatorNorm
import QICLean.Analysis.TraceMulBound

/-! Counted connected-correlation estimates at two distinct sites of the
bond-five Gaussian torus. -/

open MeasureTheory Matrix
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace PEPSProofs.FrontierFive

noncomputable section

variable {V : Type*} [DecidableEq V] {p : ℕ}

private def singletonPhysicalEquiv (i : V) : (({i} : Finset V) → Fin p) ≃ Fin p where
  toFun a := a ⟨i, Finset.mem_singleton_self i⟩
  invFun t := fun _ ↦ t
  left_inv a := by
    funext v
    exact congrArg a (Subtype.ext (Finset.mem_singleton.mp v.property).symm)
  right_inv _ := rfl

private def pairPhysicalEquiv (i j : V) (hij : i ≠ j) :
    (({i, j} : Finset V) → Fin p) ≃ Fin p × Fin p where
  toFun a := (a ⟨i, Finset.mem_insert_self _ _⟩, a ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
  invFun t := fun v ↦ if v.val = i then t.1 else t.2
  left_inv a := by
    funext v
    change (if v.val = i then _ else _) = _
    rcases Finset.mem_insert.mp v.property with h | h
    · rw [ite_eq_left h]
      exact congrArg a (Subtype.ext h.symm)
    · have hv := Finset.mem_singleton.mp h
      rw [ite_eq_right (hv.trans_ne hij.symm)]
      exact congrArg a (Subtype.ext hv.symm)
  right_inv t := by
    ext <;> simp [hij.symm]

/-- A one-site operator in the physical basis used for a singleton cut. -/
def singletonObservable (i : V) (A : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (({i} : Finset V) → Fin p) (({i} : Finset V) → Fin p) ℂ :=
  let e := singletonPhysicalEquiv (p := p) i
  Matrix.reindex e.symm e.symm A

/-- The product operator on the two-site cut, in the specified site order. -/
def pairProductObservable (i j : V) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (({i, j} : Finset V) → Fin p) (({i, j} : Finset V) → Fin p) ℂ :=
  let e := pairPhysicalEquiv (p := p) i j hij
  Matrix.reindex e.symm e.symm (A ⊗ₖ B)

theorem singletonObservable_norm (i : V) (A : Matrix (Fin p) (Fin p) ℂ) :
    ‖singletonObservable i A‖ = ‖A‖ :=
  Matrix.l2_opNorm_reindex_equiv _ _

theorem pairProductObservable_norm_le (i j : V) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ) :
    ‖pairProductObservable i j hij A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [pairProductObservable, Matrix.l2_opNorm_reindex_equiv]
  exact Matrix.l2_opNorm_kronecker_le A B

omit [DecidableEq V] in
theorem singletonObservable_isHermitian (i : V) {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    (singletonObservable i A).IsHermitian := hA.submatrix (singletonPhysicalEquiv i)

theorem pairProductObservable_isHermitian (i j : V) (hij : i ≠ j) {A B : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (pairProductObservable i j hij A B).IsHermitian := by
  have h : (A ⊗ₖ B).IsHermitian := by
    show (A ⊗ₖ B)ᴴ = A ⊗ₖ B
    rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]
  exact h.submatrix (pairPhysicalEquiv i j hij)

/-- A normalized expectation has absolute real part at most the operator
norm, including when the state is zero. -/
theorem abs_normalizedObservableExpectation_re_le_norm {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (ψ : (X → Fin p) → Y → ℂ) (A : Matrix (X → Fin p) (X → Fin p) ℂ) :
    |(normalizedObservableExpectation ψ A).re| ≤ ‖A‖ := by
  classical
  let z := observableStateNorm ψ
  let w (y : Y) (a : X → Fin p) := ψ a y
  let f (y : Y) := star (w y) ⬝ᵥ (A *ᵥ w y)
  have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h : normalizedObservableExpectation ψ A = (∑ y, f y) / (z : ℂ) := by
    change (∑ y, ∑ a, ∑ b, star (ψ a y) * A a b * ψ b y) / (z : ℂ) = _
    congr 1
    simp only [f, w, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [h]
  rcases eq_or_lt_of_le hz with hzero | hzpos
  · simp only [← hzero, Complex.ofReal_zero, div_zero, Complex.zero_re, abs_zero, norm_nonneg]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz]
  apply (div_le_iff₀ hzpos).2
  calc
    _ ≤ ∑ y, ‖f y‖ := norm_sum_le _ _
    _ ≤ ∑ y, ‖A‖ * ∑ a, Complex.normSq (ψ a y) := by
      exact Finset.sum_le_sum fun y _ ↦ by
        simpa only [f, w, Complex.sq_norm] using Matrix.norm_star_dotProduct_mulVec_le A (w y)
    _ = ‖A‖ * z := by rw [← Finset.mul_sum]; rfl

/-- A Hermitian observable has a real normalized expectation. -/
theorem normalizedObservableExpectation_ofReal_re {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (ψ : (X → Fin p) → Y → ℂ) {A : Matrix (X → Fin p) (X → Fin p) ℂ} (hA : A.IsHermitian) :
    ((normalizedObservableExpectation ψ A).re : ℂ) = normalizedObservableExpectation ψ A := by
  apply Complex.conj_eq_iff_re.mp
  let f (y : Y) (a b : X → Fin p) := star (ψ a y) * A a b * ψ b y
  change star ((∑ y, ∑ a, ∑ b, f y a b) / (observableStateNorm ψ : ℂ)) =
    (∑ y, ∑ a, ∑ b, f y a b) / (observableStateNorm ψ : ℂ)
  have hZ : star (observableStateNorm ψ : ℂ) = (observableStateNorm ψ : ℂ) := Complex.conj_ofReal _
  rw [star_div₀, hZ]
  congr 1
  simp only [star_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [f]
  rw [star_mul, star_mul, star_star, hA.apply]
  ring

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- Compute all three expectation estimates on the original draw. The
two-site input matrix and the final multiply and subtract are charged. -/
def fiveCorrelationEstimate (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (ε η : ℝ) (T : SquareTorusRows L 5 p) : Arithmetic ℝ := do
  let I := ({i, j} : Finset (TorusVertex L L)) → Fin p
  let C ← TorusArithmetic.materialize fun q : I × I ↦
    WriterT.mk (pairProductObservable i j hij A B q.1 q.2, Multiplicative.ofAdd 1)
  let a ← fiveObservableEstimate {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3) T
  let b ← fiveObservableEstimate {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3) T
  let c ← fiveObservableEstimate {i, j} (m := 2) (Matrix.of fun v w ↦ C (v, w)) (ε / 4) (η / 3) T
  WriterT.mk (c - a * b, Multiplicative.ofAdd 2)

theorem fiveCorrelationEstimate_run (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (ε η : ℝ) (T : SquareTorusRows L 5 p) :
    let a := (fiveObservableEstimate {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3) T).run
    let b := (fiveObservableEstimate {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3) T).run
    let c := (fiveObservableEstimate {i, j} (m := 2) (pairProductObservable i j hij A B) (ε / 4) (η / 3) T).run
    (fiveCorrelationEstimate i j hij A B ε η T).run =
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
  unfold fiveCorrelationEstimate
  dsimp only
  rw [run_bind, hMat, hCard, hC]
  simp only [run_bind, WriterT.run_mk, a, b, c, C]
  apply Prod.ext
  · rfl
  · change p ^ 4 * 1 + (a.2.toAdd + (b.2.toAdd + (c.2.toAdd + 2))) =
      p ^ 4 + a.2.toAdd + b.2.toAdd + c.2.toAdd + 2
    omega

/-- The real normalized expectation of a fixed observable on a torus cut. -/
def fiveTorusObservableExpectation (X : Finset (TorusVertex L L))
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (T : SquareTorusRows L 5 p) : ℝ :=
  (normalizedObservableExpectation ((exteriorCut (torusGraph L L) X).cutWavefunction T) O).re

/-- The exact connected correlation for one operator at each of two sites. -/
def fiveConnectedCorrelation (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) (T : SquareTorusRows L 5 p) : ℝ :=
  fiveTorusObservableExpectation {i, j} (pairProductObservable i j hij A B) T -
    fiveTorusObservableExpectation {i} (singletonObservable i A) T *
      fiveTorusObservableExpectation {j} (singletonObservable j B) T

omit [Fact (2 < L)] [NeZero p] in
theorem fiveConnectedCorrelation_ofReal (i j : TorusVertex L L) (hij : i ≠ j)
    {A B : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (T : SquareTorusRows L 5 p) :
    (fiveConnectedCorrelation i j hij A B T : ℂ) =
      normalizedObservableExpectation ((exteriorCut (torusGraph L L) {i, j}).cutWavefunction T)
        (pairProductObservable i j hij A B) -
      normalizedObservableExpectation ((exteriorCut (torusGraph L L) {i}).cutWavefunction T)
        (singletonObservable i A) *
      normalizedObservableExpectation ((exteriorCut (torusGraph L L) {j}).cutWavefunction T)
        (singletonObservable j B) := by
  unfold fiveConnectedCorrelation fiveTorusObservableExpectation
  rw [Complex.ofReal_sub, Complex.ofReal_mul]
  exact congrArg₂ (· - ·)
    (normalizedObservableExpectation_ofReal_re ((exteriorCut (torusGraph L L) {i, j}).cutWavefunction T)
      (pairProductObservable_isHermitian i j hij hA hB))
    (congrArg₂ (· * ·)
      (normalizedObservableExpectation_ofReal_re ((exteriorCut (torusGraph L L) {i}).cutWavefunction T)
        (singletonObservable_isHermitian i hA))
      (normalizedObservableExpectation_ofReal_re ((exteriorCut (torusGraph L L) {j}).cutWavefunction T)
        (singletonObservable_isHermitian j hB)))

private theorem fiveObservableEstimate_unit_probability (hp : 1 < p) (hlocal : FiveFullLocalSectorEstimates L p)
    (X : Finset (TorusVertex L L)) (hm : X.card ≤ 2)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (hO : ‖O‖ ≤ 1) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    (gaussianGraphLaw (torusGraph L L) 5 p).real {x |
      |(fiveObservableEstimate X (m := 2) O ε η (gaussianGraphRows x)).run.1 -
        fiveTorusObservableExpectation X O (gaussianGraphRows x)| > ε} ≤ η := by
  refine (measureReal_mono ?_).trans (fiveObservableEstimate_probability hp hlocal X hm O hε hη)
  intro x hx
  exact (mul_le_of_le_one_right hε.le hO).trans_lt hx

set_option maxHeartbeats 1200000 in
/-- The counted approximation of a connected correlation is additively
accurate with failure probability at most η, with no distance constraint. -/
theorem fiveCorrelationEstimate_probability (hp : 1 < p) (hlocal : FiveFullLocalSectorEstimates L p)
    (i j : TorusVertex L L) (hij : i ≠ j) (A B : Matrix (Fin p) (Fin p) ℂ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    (gaussianGraphLaw (torusGraph L L) 5 p).real {x |
      |(fiveCorrelationEstimate i j hij A B ε η (gaussianGraphRows x)).run.1 -
        fiveConnectedCorrelation i j hij A B (gaussianGraphRows x)| > ε} ≤ η := by
  let μ := gaussianGraphLaw (torusGraph L L) 5 p
  let S := gaussianGraphSamples (torusGraph L L) 5 p
  let a (x : S) := fiveTorusObservableExpectation {i} (singletonObservable i A) (gaussianGraphRows x)
  let b (x : S) := fiveTorusObservableExpectation {j} (singletonObservable j B) (gaussianGraphRows x)
  let c (x : S) := fiveTorusObservableExpectation {i, j} (pairProductObservable i j hij A B) (gaussianGraphRows x)
  let aEst (x : S) := (fiveObservableEstimate {i} (m := 2) (singletonObservable i A)
    (ε / 4) (η / 3) (gaussianGraphRows x)).run.1
  let bEst (x : S) := (fiveObservableEstimate {j} (m := 2) (singletonObservable j B)
    (ε / 4) (η / 3) (gaussianGraphRows x)).run.1
  let cEst (x : S) := (fiveObservableEstimate {i, j} (m := 2) (pairProductObservable i j hij A B)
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
    fiveObservableEstimate_unit_probability hp hlocal {i} (by simp) _ hAn hε' hη'
  have hb : μ.real Bb ≤ η / 3 :=
    fiveObservableEstimate_unit_probability hp hlocal {j} (by simp) _ hBn hε' hη'
  have hc : μ.real Bc ≤ η / 3 :=
    fiveObservableEstimate_unit_probability hp hlocal {i, j} (by simp [Finset.card_pair hij]) _ hCn hε' hη'
  refine (measureReal_mono (s₂ := Ba ∪ Bb ∪ Bc) ?_).trans ?_
  · intro x hx
    by_contra hout
    have haGood : |aEst x - a x| ≤ ε / 4 := le_of_not_gt fun h ↦ hout (Or.inl (Or.inl h))
    have hbGood : |bEst x - b x| ≤ ε / 4 := le_of_not_gt fun h ↦ hout (Or.inl (Or.inr h))
    have hcGood : |cEst x - c x| ≤ ε / 4 := le_of_not_gt fun h ↦ hout (Or.inr h)
    have habs : |a x| ≤ 1 := (abs_normalizedObservableExpectation_re_le_norm _ _).trans hAn
    have hbabs : |b x| ≤ 1 := (abs_normalizedObservableExpectation_re_le_norm _ _).trans hBn
    have herr := connectedCorrelation_additive_error habs hbabs hε.le hε1 haGood hbGood hcGood
    have hRun : (fiveCorrelationEstimate i j hij A B ε η (gaussianGraphRows x)).run.1 =
        cEst x - aEst x * bEst x :=
      congrArg Prod.fst (fiveCorrelationEstimate_run i j hij A B ε η (gaussianGraphRows x))
    change ε < |(fiveCorrelationEstimate i j hij A B ε η (gaussianGraphRows x)).run.1 -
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
theorem fiveCorrelationEstimate_count (i j : TorusVertex L L) (hij : i ≠ j)
    (A B : Matrix (Fin p) (Fin p) ℂ) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (T : SquareTorusRows L 5 p) :
    ((fiveCorrelationEstimate i j hij A B ε η T).run.2.toAdd : ℝ) ≤
      (p : ℝ) ^ 4 + 3 * fiveObservableCostBound (Fintype.card (TorusVertex L L)) p 2 (ε / 4) (η / 3) + 2 := by
  have hε' : 0 < ε / 4 := by positivity
  have hε'1 : ε / 4 ≤ 1 := by linarith
  have hη' : 0 < η / 3 := by positivity
  have hη'1 : η / 3 ≤ 1 := by linarith
  have ha := fiveObservableEstimate_count {i} (m := 2) (by simp) (singletonObservable i A) hε' hε'1 hη' hη'1 T
  have hb := fiveObservableEstimate_count {j} (m := 2) (by simp) (singletonObservable j B) hε' hε'1 hη' hη'1 T
  have hc := fiveObservableEstimate_count {i, j} (m := 2) (by simp [Finset.card_pair hij])
    (pairProductObservable i j hij A B) hε' hε'1 hη' hη'1 T
  have hRun := fiveCorrelationEstimate_run i j hij A B ε η T
  dsimp only at hRun
  rw [hRun]
  change ((p ^ 4 +
      (fiveObservableEstimate {i} (m := 2) (singletonObservable i A) (ε / 4) (η / 3) T).run.2.toAdd +
      (fiveObservableEstimate {j} (m := 2) (singletonObservable j B) (ε / 4) (η / 3) T).run.2.toAdd +
      (fiveObservableEstimate {i, j} (m := 2) (pairProductObservable i j hij A B)
        (ε / 4) (η / 3) T).run.2.toAdd + 2 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

end

end PEPSProofs.FrontierFive
