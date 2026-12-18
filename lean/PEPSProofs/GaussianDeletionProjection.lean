import PEPSProofs.GaussianDeletion

/-!
# The matrix charge after the bath trace and a finite family of observables

These identities connect the Gaussian quadratic form with the actual
partial-trace coordinates `Tr_a[(G ⊗ I) Δ (G* ⊗ I)]/k`. The tested output
observable is supplied by its coefficients in a fixed row basis.
-/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ENNReal

namespace PEPSProofs

variable {A L I S U : Type*} [Fintype A] [Fintype L] [Fintype I]
variable [DecidableEq A]

/-- The coefficients of a row observable after lifting by the bath identity. -/
def deletionBathObservable (H : L × L → ℂ) (r : (A × L) × (A × L)) : ℂ :=
  if r.1.1 = r.2.1 then H (r.1.2, r.2.2) else 0

theorem deletionBathObservable_trace_zero (H : L × L → ℂ) (hTr : ∑ i : L, H (i, i) = 0) :
    ∑ r : A × L, deletionBathObservable H (r, r) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [deletionBathObservable, hTr]

theorem deletionBathObservable_normSq (H : L × L → ℂ) :
    (∑ r : (A × L) × (A × L), Complex.normSq (deletionBathObservable H r)) =
      (Fintype.card A : ℝ) * ∑ a : L × L, Complex.normSq (H a) := by
  classical
  calc
    _ = ∑ a : (A × A) × (L × L),
        if a.1.1 = a.1.2 then Complex.normSq (H a.2) else 0 := by
      apply Fintype.sum_equiv (Equiv.prodProdProdComm A L A L)
      intro a
      simp only [deletionBathObservable, Equiv.prodProdProdComm]
      by_cases h : a.1.1 = a.2.1 <;> simp [h]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      simp [nsmul_eq_mul]

/-- One output entry of the normalized linear map, leaving spectator
coordinates untouched. `B` is the input block at that spectator coordinate. -/
noncomputable def deletionOutputEntry (B : I × I → ℂ) (g : Sample ((A × L) × I)) (r : L × L) : ℂ :=
  ∑ a : A, ∑ ij : I × I, B ij * (coordinate ((a, r.1), ij.1) g *
    conj (coordinate ((a, r.2), ij.2) g)) / (Fintype.card (A × L) : ℂ)

/-- Pairing the bath-traced output against its observable is the precise
quadratic-form contraction used by the Gaussian Wick bound. -/
theorem deletion_output_pairing (H : L × L → ℂ) (B : I × I → ℂ) (g : Sample ((A × L) × I)) :
    deletionRawQuadratic (deletionRowCoefficient (deletionBathObservable H) B) g =
      ∑ r : L × L, H r * deletionOutputEntry B g r := by
  classical
  let perm : (((A × L) × I) × ((A × L) × I)) ≃ (L × L) × (A × A) × (I × I) :=
    { toFun := fun x => ((x.1.1.2, x.2.1.2), ((x.1.1.1, x.2.1.1), (x.1.2, x.2.2)))
      invFun := fun y => (((y.2.1.1, y.1.1), y.2.2.1), ((y.2.1.2, y.1.2), y.2.2.2))
      left_inv := by rintro ⟨⟨⟨a, l⟩, i⟩, ⟨⟨b, m⟩, j⟩⟩; rfl
      right_inv := by rintro ⟨⟨l, m⟩, ⟨a, b⟩, ⟨i, j⟩⟩; rfl }
  let term (r : L × L) (ab : A × A) (ij : I × I) :=
    H r * (B ij * (coordinate ((ab.1, r.1), ij.1) g *
      conj (coordinate ((ab.2, r.2), ij.2) g)) / (Fintype.card (A × L) : ℂ))
  calc
    _ = ∑ q : (L × L) × (A × A) × (I × I),
        if q.2.1.1 = q.2.1.2 then term q.1 q.2.1 q.2.2 else 0 := by
      unfold deletionRawQuadratic
      refine Fintype.sum_equiv perm _ _ fun x => ?_
      simp only [perm, Equiv.coe_fn_mk, deletionRowCoefficient, deletionBathObservable, term]
      by_cases h : x.1.1.1 = x.2.1.1
      · simp only [ite_eq_left h, div_eq_mul_inv]
        ring
      · simp only [ite_eq_right h, zero_mul, zero_div]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun r => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp [Finset.sum_ite_eq, term, deletionOutputEntry, Finset.mul_sum]

section ExpectedCharge

variable [DecidableEq L] [DecidableEq I] [Fintype S] [Fintype U]

/-- The local matrix numerator summed over normalized trace-free observables
and spectator entries. There is no independence assumption on these blocks,
as the bound holds conditional on fixed incoming blocks. -/
theorem deletion_matrix_numerator_bound (basis : U → L × L → ℂ) (blocks : S → I × I → ℂ)
    (hTr : ∀ j, ∑ l : L, basis j (l, l) = 0)
    (hNorm : ∀ j, ∑ l : L × L, Complex.normSq (basis j l) = 1)
    (eigenvalue : I → ℝ) (hEigenvalue : ∀ j, 0 ≤ eigenvalue j) (hSum : ∑ j, eigenvalue j = 1)
    (hk : 2 < Fintype.card (A × L)) :
    (∫⁻ g, ∑ q : U × S, ENNReal.ofReal
      (Complex.normSq (∑ r : L × L, basis q.1 r * deletionOutputEntry (blocks q.2) g r) *
        (deletionTraceReadout eigenvalue g ^ 2)⁻¹) ∂law ((A × L) × I)) ≤
      ENNReal.ofReal (((Fintype.card A : ℝ) * Fintype.card U *
        ∑ s : S, ∑ i : I × I, Complex.normSq (blocks s i)) /
        (((Fintype.card (A × L) : ℝ) - 1) * ((Fintype.card (A × L) : ℝ) - 2))) := by
  let k : ℝ := Fintype.card (A × L)
  have hk₂ : 2 < k := by
    change (2 : ℝ) < (Fintype.card (A × L) : ℝ)
    exact_mod_cast hk
  have hk₁ : 0 < k - 1 := by linarith
  let denominator := (k - 1) * (k - 2)
  have hd : 0 ≤ denominator := mul_nonneg hk₁.le (sub_nonneg.mpr hk₂.le)
  have hCoord (i : (A × L) × I) : Measurable (coordinate i : Sample ((A × L) × I) → ℂ) := by
    change Measurable (fun g => coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  rw [lintegral_finsetSum _ (fun q _ => by
    simp only [deletionOutputEntry, deletionTraceReadout]; fun_prop)]
  calc
    _ ≤ ∑ q : U × S, ENNReal.ofReal ((Fintype.card A : ℝ) *
        (∑ i : I × I, Complex.normSq (blocks q.2 i)) / denominator) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have h := deletion_row_observable_inverse_second
        (deletionBathObservable (basis q.1) (A := A)) (blocks q.2)
        (deletionBathObservable_trace_zero _ (hTr q.1)) eigenvalue hEigenvalue hSum hk
      simp only [deletion_output_pairing, deletionBathObservable_normSq, hNorm, mul_one] at h
      exact h
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
          Complex.normSq_nonneg (blocks q.2 i))) hd)]
      congr 1
      rw [Fintype.sum_prod_type]
      dsimp only
      simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring

/-- The matrix charge for the ordinary expectation of the output coordinate
norm, with each coordinate divided by the same random normalization. -/
theorem deletion_matrix_integral_bound (basis : U → L × L → ℂ) (blocks : S → I × I → ℂ)
    (hTr : ∀ j, ∑ l : L, basis j (l, l) = 0)
    (hNorm : ∀ j, ∑ l : L × L, Complex.normSq (basis j l) = 1)
    (eigenvalue : I → ℝ) (hEigenvalue : ∀ j, 0 ≤ eigenvalue j) (hSum : ∑ j, eigenvalue j = 1)
    (hk : 2 < Fintype.card (A × L)) :
    let f := fun g : Sample ((A × L) × I) => ∑ q : U × S, Complex.normSq
      ((∑ r : L × L, basis q.1 r * deletionOutputEntry (blocks q.2) g r) /
        (deletionTraceReadout eigenvalue g : ℂ))
    Integrable f (law ((A × L) × I)) ∧ (∫ g, f g ∂law ((A × L) × I)) ≤
      ((Fintype.card A : ℝ) * Fintype.card U * ∑ s : S, ∑ i : I × I, Complex.normSq (blocks s i)) /
        (((Fintype.card (A × L) : ℝ) - 1) * ((Fintype.card (A × L) : ℝ) - 2)) := by
  intro f
  have hk₂ : (2 : ℝ) < (Fintype.card (A × L) : ℝ) := by exact_mod_cast hk
  have hk₁ : 0 < (Fintype.card (A × L) : ℝ) - 1 := by linarith
  have hCoord (i : (A × L) × I) : Measurable (coordinate i : Sample ((A × L) × I) → ℂ) := by
    change Measurable (fun g => coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hf : Measurable f := by
    simp only [f, deletionOutputEntry, deletionTraceReadout]
    fun_prop
  apply deletion_integrable_and_integral_le hf
    (fun _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)) (mul_nonneg hk₁.le (sub_nonneg.mpr hk₂.le)))
  have hOf (g : Sample ((A × L) × I)) : ENNReal.ofReal (f g) =
      ∑ q : U × S, ENNReal.ofReal
        (Complex.normSq (∑ r : L × L, basis q.1 r * deletionOutputEntry (blocks q.2) g r) *
          (deletionTraceReadout eigenvalue g ^ 2)⁻¹) := by
    unfold f
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
    simp only [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two]
    simp only [div_eq_mul_inv]
  simp_rw [hOf]
  exact deletion_matrix_numerator_bound basis blocks hTr hNorm eigenvalue hEigenvalue hSum hk

end ExpectedCharge

/-- On `o` selected five-dimensional legs, the coefficient obtained by
summing `24^o` traceless observables is exactly the paper's matrix charge. -/
theorem deletion_matrix_charge_five (a : ℝ) (o : ℕ) (ha : 0 < a) (hk : 2 < a * 5 ^ o) :
    a * 24 ^ o / ((a * 5 ^ o - 1) * (a * 5 ^ o - 2)) =
      ((a * 5 ^ o) ^ 2 / ((a * 5 ^ o - 1) * (a * 5 ^ o - 2))) *
        (1 - 1 / 25) ^ o / a := by
  have hPow : (1 - 1 / 25 : ℝ) ^ o = 24 ^ o / ((5 : ℝ) ^ o) ^ 2 := by
    rw [show (1 - 1 / 25 : ℝ) = 24 / 5 ^ 2 by norm_num, div_pow,
      ← pow_mul, Nat.mul_comm 2 o, pow_mul]
  rw [hPow]
  have hk₁ : 0 < a * 5 ^ o - 1 := by linarith
  have hk₂ : 0 < a * 5 ^ o - 2 := sub_pos.mpr hk
  field_simp

end PEPSProofs
