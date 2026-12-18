import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Deterministic error propagation for projector outcomes, local observables, and
connected correlations in the manuscript's `ext:thm:fullobservables`. -/

namespace PEPSProofs

open scoped BigOperators Matrix

private theorem estimated_product_error {x y xEst yEst a b : ℝ}
    (hx : |xEst - x| ≤ a) (hy : |yEst - y| ≤ b) :
    |xEst * yEst - x * y| ≤ a * |y| + |x| * b + a * b := by
  rw [show xEst * yEst - x * y =
    (xEst - x) * y + x * (yEst - y) + (xEst - x) * (yEst - y) by ring]
  calc
    _ ≤ |(xEst - x) * y| + |x * (yEst - y)| + |(xEst - x) * (yEst - y)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

/-- The product of the Born probability and the norm estimates the projected norm. -/
theorem projectedNorm_relative_error {q z qEst zEst ε : ℝ}
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hqEst : |qEst - q| ≤ (ε / 3) * q) (hzEst : |zEst - z| ≤ (ε / 3) * z) :
    |qEst * zEst - q * z| ≤ ε * (q * z) := by
  have h := estimated_product_error hqEst hzEst
  rw [abs_of_nonneg hq, abs_of_nonneg hz] at h
  refine h.trans ?_
  have hconst : 2 * (ε / 3) + (ε / 3) ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε1)]
  convert mul_le_mul_of_nonneg_right hconst (mul_nonneg hq hz) using 1
  ring

/-- Relative control of a projected norm and the full norm controls the Born ratio. -/
theorem projectorProbability_relative_error {n z nEst zEst ε : ℝ}
    (hn : 0 ≤ n) (hz : 0 < z) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hnEst : |nEst - n| ≤ (ε / 3) * n) (hzEst : |zEst - z| ≤ (ε / 3) * z) :
    |nEst / zEst - n / z| ≤ ε * (n / z) := by
  have hδ : ε / 3 ≤ 1 / 3 := by linarith
  have hden : (1 - ε / 3) * z ≤ zEst := by
    have := (abs_le.mp hzEst).1
    linarith
  have hzEstpos : 0 < zEst :=
    (mul_pos (by linarith) hz).trans_le hden
  have habs : |(nEst - n) * z - n * (zEst - z)| ≤ (2 * (ε / 3)) * (n * z) := by
    calc
      _ ≤ |(nEst - n) * z| + |n * (zEst - z)| := abs_sub _ _
      _ ≤ ((ε / 3) * n) * z + n * ((ε / 3) * z) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hz.le, abs_of_nonneg hn]
        exact add_le_add (mul_le_mul_of_nonneg_right hnEst hz.le) (mul_le_mul_of_nonneg_left hzEst hn)
      _ = _ := by ring
  rw [div_sub_div _ _ hzEstpos.ne' hz.ne', abs_div, abs_of_pos (mul_pos hzEstpos hz)]
  apply (div_le_iff₀ (mul_pos hzEstpos hz)).mpr
  rw [show nEst * z - zEst * n = (nEst - n) * z - n * (zEst - z) by ring]
  refine habs.trans ?_
  have hscale : 2 * (ε / 3) * z ≤ ε * zEst := by
    calc
      _ ≤ ε * ((1 - ε / 3) * z) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hz.le
        nlinarith [mul_nonneg hε (sub_nonneg.mpr hε1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hden hε
  calc
    _ = n * (2 * (ε / 3) * z) := by ring
    _ ≤ n * (ε * zEst) := mul_le_mul_of_nonneg_left hscale hn
    _ = ε * (n / z) * (zEst * z) := by field_simp

/-- Propagate the error in the three expectations in a connected correlation. -/
theorem connectedCorrelation_additive_error {a b c aEst bEst cEst ε : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (haEst : |aEst - a| ≤ ε / 4) (hbEst : |bEst - b| ≤ ε / 4) (hcEst : |cEst - c| ≤ ε / 4) :
    |(cEst - aEst * bEst) - (c - a * b)| ≤ ε := by
  rw [show (cEst - aEst * bEst) - (c - a * b) = (cEst - c) - (aEst * bEst - a * b) by ring]
  calc
    _ ≤ |cEst - c| + |aEst * bEst - a * b| := abs_sub _ _
    _ ≤ ε / 4 + (ε / 4 * |b| + |a| * (ε / 4) + (ε / 4) * (ε / 4)) :=
      add_le_add hcEst (estimated_product_error haEst hbEst)
    _ ≤ ε / 4 + (ε / 4 * 1 + 1 * (ε / 4) + (ε / 4) * (ε / 4)) := by
      gcongr
    _ ≤ ε := by nlinarith [mul_nonneg hε (sub_nonneg.mpr hε1)]

section ProjectorExpansion

variable {p : ℕ}

private def phase (k : Fin 4) : ℂ := ![1, -1, Complex.I, -Complex.I] k

private noncomputable def halfRoot : ℂ := (Real.sqrt (1 / 2) : ℂ)

private theorem normSq_halfRoot : Complex.normSq halfRoot = 1 / 2 := by
  simp [halfRoot, Complex.normSq_ofReal]

private theorem halfRoot_sq : halfRoot ^ 2 = 1 / 2 := by
  rw [halfRoot, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Standard basis vectors on the diagonal and normalized real and imaginary
superpositions of two basis vectors off the diagonal. -/
noncomputable def projectorExpansionVector (i j : Fin p) (k : Fin 4) (x : Fin p) : ℂ :=
  if i = j then (if x = i then 1 else 0)
  else if x = i then halfRoot else if x = j then phase k * halfRoot else 0

theorem projectorExpansionVector_unit (i j : Fin p) (k : Fin 4) :
    ∑ x, Complex.normSq (projectorExpansionVector i j k x) = 1 := by
  by_cases hij : i = j
  · simp [projectorExpansionVector, hij, apply_ite Complex.normSq]
  · have hk : Complex.normSq (phase k) = 1 := by
      fin_cases k <;> norm_num [phase, Complex.normSq_apply]
    have h (x : Fin p) : Complex.normSq (projectorExpansionVector i j k x) =
        (if x = i then 1 / 2 else 0) + (if x = j then 1 / 2 else 0) := by
      rcases eq_or_ne x i with rfl | hxi
      · simp [projectorExpansionVector, hij, normSq_halfRoot]
      rcases eq_or_ne x j with rfl | hxj
      · simp [projectorExpansionVector, hij, hxi, hk, normSq_halfRoot]
      · simp [projectorExpansionVector, hij, hxi, hxj]
    simp_rw [h, Finset.sum_add_distrib]
    norm_num

private noncomputable def matrixUnitWeight (i j : Fin p) (k : Fin 4) : ℂ :=
  if i = j then (if k = 0 then 1 else 0) else phase k / 2

private theorem norm_matrixUnitWeight_le_one (i j : Fin p) (k : Fin 4) :
    ‖matrixUnitWeight i j k‖ ≤ 1 := by
  by_cases hij : i = j
  · by_cases hk : k = 0 <;> simp [matrixUnitWeight, hij, hk]
  · fin_cases k <;> norm_num [matrixUnitWeight, hij, phase, norm_div]

private theorem matrixUnit_eq_projector_sum (i j a b : Fin p) :
    (∑ k, matrixUnitWeight i j k *
      (projectorExpansionVector i j k a * star (projectorExpansionVector i j k b))) =
      if a = i ∧ b = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [matrixUnitWeight, projectorExpansionVector, ha, hb]
  · have hs : (starRingEnd ℂ) halfRoot = halfRoot := by simp [halfRoot]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      try solve | exact (hij (hai.symm.trans haj)).elim | exact (hij (hbi.symm.trans hbj)).elim
    all_goals
      norm_num [matrixUnitWeight, projectorExpansionVector, hij, Ne.symm hij, hai, haj, hbi, hbj,
        Fin.sum_univ_succ, Fin.sum_univ_two, phase, Complex.star_def, hs]
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq, halfRoot_sq]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An index lists the two matrix-unit configurations and one phase per site. -/
abbrev ProductProjectorIndex (X : Type*) (p : ℕ) :=
  (X → Fin p) × (X → Fin p) × (X → Fin 4)

theorem card_productProjectorIndex :
    Fintype.card (ProductProjectorIndex X p) = (4 * p ^ 2) ^ Fintype.card X := by
  simp [ProductProjectorIndex, mul_pow, pow_two, mul_assoc, mul_comm]

theorem card_productProjectorIndex_le {m : ℕ} (hp : 0 < p) (hX : Fintype.card X ≤ m) :
    Fintype.card (ProductProjectorIndex X p) ≤ (4 * p ^ 2) ^ m := by
  rw [card_productProjectorIndex]
  exact Nat.pow_le_pow_right (by positivity) hX

/-- The tensor product of the local rank-one projectors on the support. -/
noncomputable def productProjectorMatrix (φ : X → Fin p → ℂ) :
    Matrix (X → Fin p) (X → Fin p) ℂ :=
  Matrix.of fun a b => ∏ x, φ x (a x) * star (φ x (b x))

noncomputable def productProjectorVectors (j : ProductProjectorIndex X p) : X → Fin p → ℂ :=
  fun x => projectorExpansionVector (j.1 x) (j.2.1 x) (j.2.2 x)

omit [Fintype X] [DecidableEq X] in
theorem productProjectorVectors_unit (j : ProductProjectorIndex X p) (x : X) :
    ∑ a, Complex.normSq (productProjectorVectors j x a) = 1 :=
  projectorExpansionVector_unit (j.1 x) (j.2.1 x) (j.2.2 x)

noncomputable def productProjectorWeight (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (j : ProductProjectorIndex X p) : ℂ :=
  O j.1 j.2.1 * ∏ x, matrixUnitWeight (j.1 x) (j.2.1 x) (j.2.2 x)

omit [DecidableEq X] in
private theorem prod_matrixUnit (a b u v : X → Fin p) :
    (∏ x, if u x = a x ∧ v x = b x then (1 : ℂ) else 0) =
      if u = a ∧ v = b then 1 else 0 := by
  classical
  by_cases he : u = a ∧ v = b
  · simp [he]
  · rw [ite_eq_right he]
    have hex : ∃ x, ¬ (u x = a x ∧ v x = b x) := by
      by_contra hall
      push Not at hall
      exact he ⟨funext fun x => (hall x).1, funext fun x => (hall x).2⟩
    obtain ⟨x, hx⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)

/-- Expand any matrix on a finite support into explicit product projectors. -/
theorem productProjectorExpansion (O : Matrix (X → Fin p) (X → Fin p) ℂ) :
    O = ∑ j : ProductProjectorIndex X p,
      productProjectorWeight O j • productProjectorMatrix (productProjectorVectors j) := by
  classical
  ext u v
  symm
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, productProjectorMatrix,
    Matrix.of_apply, productProjectorWeight, productProjectorVectors, ProductProjectorIndex,
    Fintype.sum_prod_type]
  calc
    _ = ∑ a : X → Fin p, ∑ b : X → Fin p, O a b *
        ∏ x, (if u x = a x ∧ v x = b x then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
      congr 1
      simp_rw [← matrixUnit_eq_projector_sum]
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : X => (Finset.univ : Finset (Fin 4)))
          (fun x k => matrixUnitWeight (a x) (b x) k *
            (projectorExpansionVector (a x) (b x) k (u x) *
              star (projectorExpansionVector (a x) (b x) k (v x))))).symm
    _ = O u v := by
      simp_rw [prod_matrixUnit, mul_ite, mul_one, mul_zero]
      simp [ite_and]

open scoped Matrix.Norms.L2Operator

theorem norm_productProjectorWeight_le (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (j : ProductProjectorIndex X p) : ‖productProjectorWeight O j‖ ≤ ‖O‖ := by
  classical
  have hentry : ‖O j.1 j.2.1‖ ≤ ‖O‖ := by
    let e := EuclideanSpace.single j.2.1 (1 : ℂ)
    have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (X → Fin p) ℂ).symm
      (O *ᵥ (e : EuclideanSpace ℂ (X → Fin p)))) j.1).trans (O.l2_opNorm_mulVec e)
    simpa [e] using h
  have hproduct : ‖∏ x, matrixUnitWeight (j.1 x) (j.2.1 x) (j.2.2 x)‖ ≤ 1 :=
    (Finset.norm_prod_le _ _).trans <| by
      calc
        _ ≤ ∏ _ : X, (1 : ℝ) := by
          gcongr with x
          exact norm_matrixUnitWeight_le_one (j.1 x) (j.2.1 x) (j.2.2 x)
        _ = 1 := Finset.prod_const_one
  simpa only [productProjectorWeight, norm_mul, mul_one] using
    mul_le_mul hentry hproduct (norm_nonneg _) (norm_nonneg _)

/-- Combine the real projector estimates using the observable's expansion. -/
noncomputable def observableEstimate (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (qEst : ProductProjectorIndex X p → ℝ) : ℝ :=
  ∑ j, (productProjectorWeight O j * (qEst j : ℂ)).re

/-- The normalized expectation may be evaluated as a linear functional on the
support. Uniform absolute accuracy of the product-projector expectations
gives an error bounded by the number of terms times the operator norm. -/
theorem observableEstimate_additive_error (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (E : Matrix (X → Fin p) (X → Fin p) ℂ →ₗ[ℂ] ℂ) (q qEst : ProductProjectorIndex X p → ℝ)
    {δ : ℝ}
    (hE : ∀ j, E (productProjectorMatrix (productProjectorVectors j)) = (q j : ℂ))
    (h : ∀ j, |qEst j - q j| ≤ δ) :
    |observableEstimate O qEst - (E O).re| ≤
      (((4 * p ^ 2) ^ Fintype.card X : ℕ) : ℝ) * ‖O‖ * δ := by
  have hexact : E O = ∑ j, productProjectorWeight O j * (q j : ℂ) := by
    conv_lhs => rw [productProjectorExpansion O]
    simp only [map_sum, map_smul, hE, smul_eq_mul]
  rw [observableEstimate, hexact, ← Complex.re_sum, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Complex.ofReal_sub]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _j : ProductProjectorIndex X p, ‖O‖ * δ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (norm_productProjectorWeight_le O j) (h j)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_productProjectorIndex, nsmul_eq_mul, mul_assoc]

/-- The Born probabilities are at most one, so relative projector accuracy at
the displayed tolerance gives the manuscript's additive operator-norm guarantee. -/
theorem observableEstimate_relative_inputs (O : Matrix (X → Fin p) (X → Fin p) ℂ)
    (E : Matrix (X → Fin p) (X → Fin p) ℂ →ₗ[ℂ] ℂ) (q qEst : ProductProjectorIndex X p → ℝ)
    (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ j, E (productProjectorMatrix (productProjectorVectors j)) = (q j : ℂ))
    (hprob : ∀ j, q j ≤ 1)
    (h : ∀ j, |qEst j - q j| ≤
      (ε / (((4 * p ^ 2) ^ Fintype.card X : ℕ) : ℝ)) * q j) :
    |observableEstimate O qEst - (E O).re| ≤ ε * ‖O‖ := by
  let K : ℝ := ((4 * p ^ 2) ^ Fintype.card X : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  have h' j : |qEst j - q j| ≤ ε / K := by
    exact (h j).trans (mul_le_of_le_one_right (div_nonneg hε hK.le) (hprob j))
  refine (observableEstimate_additive_error O E q qEst hE h').trans_eq ?_
  change K * ‖O‖ * (ε / K) = ε * ‖O‖
  field_simp

variable {Y : Type*} [Fintype Y]

/-- The product vector determined by the prescribed vectors at the sites. -/
noncomputable def productProjectorVector (φ : X → Fin p → ℂ) (a : X → Fin p) : ℂ :=
  ∏ x, φ x (a x)

omit [DecidableEq X] in
theorem productProjectorMatrix_eq_vecMulVec (φ : X → Fin p → ℂ) :
    productProjectorMatrix φ =
      Matrix.vecMulVec (productProjectorVector φ) (star (productProjectorVector φ)) := by
  ext a b
  simp [productProjectorMatrix, productProjectorVector, Matrix.vecMulVec_apply,
    ← Finset.prod_mul_distrib]

theorem productProjectorVector_unit (φ : X → Fin p → ℂ)
    (hφ : ∀ x, ∑ a, Complex.normSq (φ x a) = 1) :
    ∑ a, Complex.normSq (productProjectorVector φ a) = 1 := by
  simp_rw [productProjectorVector, map_prod]
  calc
    _ = ∏ x, ∑ a, Complex.normSq (φ x a) := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : X => (Finset.univ : Finset (Fin p)))
          (fun x a => Complex.normSq (φ x a))).symm
    _ = 1 := by simp only [hφ, Finset.prod_const_one]

/-- Unnormalized squared norm of the state in the support and exterior basis. -/
noncomputable def observableStateNorm (ψ : (X → Fin p) → Y → ℂ) : ℝ :=
  ∑ y, ∑ a, Complex.normSq (ψ a y)

omit [DecidableEq X] in
/-- Contract the prescribed product vector into the state on its support. -/
noncomputable def projectedStateNorm (ψ : (X → Fin p) → Y → ℂ) (φ : X → Fin p → ℂ) : ℝ :=
  ∑ y, Complex.normSq (∑ a, star (productProjectorVector φ a) * ψ a y)

/-- Contracting each local unit vector into the state preserves the squared
norm of the state obtained by applying the product projector. -/
theorem projectedStateNorm_eq_matrix_projection (ψ : (X → Fin p) → Y → ℂ)
    (φ : X → Fin p → ℂ) (hφ : ∀ x, ∑ a, Complex.normSq (φ x a) = 1) :
    projectedStateNorm ψ φ =
      ∑ y, ∑ a, Complex.normSq ((productProjectorMatrix φ *ᵥ (fun b => ψ b y)) a) := by
  unfold projectedStateNorm
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.mulVec, dotProduct, productProjectorMatrix_eq_vecMulVec,
    Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc, ← Finset.mul_sum, map_mul,
    ← Finset.sum_mul, productProjectorVector_unit φ hφ, one_mul]

/-- A local observable acts on the support, and its expectation traces over the
exterior basis. -/
noncomputable def normalizedObservableExpectation (ψ : (X → Fin p) → Y → ℂ) :
    Matrix (X → Fin p) (X → Fin p) ℂ →ₗ[ℂ] ℂ where
  toFun O := (∑ y, ∑ a, ∑ b, star (ψ a y) * O a b * ψ b y) / (observableStateNorm ψ : ℂ)
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' c A := by
    change (∑ y, ∑ a, ∑ b, star (ψ a y) * (c * A a b) * ψ b y) / (observableStateNorm ψ : ℂ) =
      c * ((∑ y, ∑ a, ∑ b, star (ψ a y) * A a b * ψ b y) / (observableStateNorm ψ : ℂ))
    rw [← mul_div_assoc]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The expectation of a product projector is the Born ratio of the corresponding
projected state norm and the original state norm. -/
theorem normalizedObservableExpectation_productProjector (ψ : (X → Fin p) → Y → ℂ)
    (φ : X → Fin p → ℂ) :
    normalizedObservableExpectation ψ (productProjectorMatrix φ) =
      ((projectedStateNorm ψ φ / observableStateNorm ψ : ℝ) : ℂ) := by
  unfold normalizedObservableExpectation projectedStateNorm
  rw [LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_div]
  congr 1
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Complex.mul_conj, mul_comm, productProjectorMatrix_eq_vecMulVec]
  simp only [map_sum, map_mul, Complex.star_def, starRingEnd_self_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum, Matrix.vecMulVec_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- A product of local unit vectors gives a Born probability at most one. -/
theorem projectedStateNorm_div_le_one (ψ : (X → Fin p) → Y → ℂ) (φ : X → Fin p → ℂ)
    (hφ : ∀ x, ∑ a, Complex.normSq (φ x a) = 1) :
    projectedStateNorm ψ φ / observableStateNorm ψ ≤ 1 := by
  have hnorm : 0 ≤ observableStateNorm ψ := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases eq_or_lt_of_le hnorm with hZ | hZ
  · simp [← hZ]
  rw [div_le_one hZ]
  unfold projectedStateNorm observableStateNorm
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Complex.sq_norm]
  calc
    _ ≤ (∑ a, ‖productProjectorVector φ a‖ * ‖ψ a y‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul, norm_star] using
        norm_sum_le Finset.univ (fun a => star (productProjectorVector φ a) * ψ a y)
    _ ≤ (∑ a, ‖productProjectorVector φ a‖ ^ 2) * ∑ a, ‖ψ a y‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = _ := by simp only [Complex.sq_norm, productProjectorVector_unit φ hφ, one_mul]

/-- Estimating the explicit family of Born probabilities suffices for an additive
expectation estimate on this state. The only inputs to the linear combination
are the outcome estimates. -/
theorem observableEstimate_projectedStateNorm_inputs (ψ : (X → Fin p) → Y → ℂ)
    (O : Matrix (X → Fin p) (X → Fin p) ℂ) (qEst : ProductProjectorIndex X p → ℝ)
    (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, let q := projectedStateNorm ψ (productProjectorVectors j) / observableStateNorm ψ
      |qEst j - q| ≤ (ε / (((4 * p ^ 2) ^ Fintype.card X : ℕ) : ℝ)) * q) :
    |observableEstimate O qEst - (normalizedObservableExpectation ψ O).re| ≤ ε * ‖O‖ :=
  observableEstimate_relative_inputs O (normalizedObservableExpectation ψ)
    (fun j => projectedStateNorm ψ (productProjectorVectors j) / observableStateNorm ψ)
    qEst hp hε
    (fun j => normalizedObservableExpectation_productProjector ψ (productProjectorVectors j))
    (fun j => projectedStateNorm_div_le_one ψ (productProjectorVectors j)
      (productProjectorVectors_unit j))
    h

end ProjectorExpansion

end PEPSProofs
