import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Complex.Order

/-! The boundary Gram comparison from the uniform reference singular-value gap. -/

open scoped ComplexOrder InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The gap is stable under a perturbation of operator norm at most a quarter of the gap.
A rescaling of magnitude at least one preserves the comparison. -/
theorem two_coherentNormSq_le_recorded (C R R₀ : E →L[ℂ] F) {δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ‖C‖ ≤ δ / 4) (hR : ‖R - R₀‖ ≤ δ / 4)
    (hR₀ : ∀ x, δ * ‖x‖ ≤ ‖R₀ x‖) (c : ℂ) (hc : 1 ≤ ‖c‖) (x : E) :
    2 * ‖C x‖ ^ 2 ≤ ‖(c • R) x‖ ^ 2 := by
  have hC' : ‖C x‖ ≤ (δ / 4) * ‖x‖ :=
    (C.le_opNorm x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hR' : ‖(R - R₀) x‖ ≤ (δ / 4) * ‖x‖ :=
    ((R - R₀).le_opNorm x).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hL : (3 * δ / 4) * ‖x‖ ≤ ‖R x‖ := by
    have htriangle := norm_sub_norm_le (R₀ x) (R x)
    rw [norm_sub_rev] at htriangle
    rw [sub_apply] at hR'
    linarith [hR₀ x]
  have hscale : ‖R x‖ ≤ ‖(c • R) x‖ := by
    rw [smul_apply, norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  have htwo : 2 * ‖C x‖ ≤ ‖(c • R) x‖ := by
    have hprod : 0 ≤ δ * ‖x‖ := mul_nonneg hδ (norm_nonneg _)
    linarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖C x‖) htwo 2,
    sq_nonneg ‖C x‖]

/-- Pointwise domination of squared norms is the positive-semidefinite Gram comparison. -/
theorem gram_sub_two_gram_isPositive (C R : E →L[ℂ] F)
    (h : ∀ x, 2 * ‖C x‖ ^ 2 ≤ ‖R x‖ ^ 2) :
    (R.adjoint.comp R - (2 : ℕ) • (C.adjoint.comp C)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  constructor
  · have hgram (T : E →L[ℂ] F) : IsSelfAdjoint (T.adjoint.comp T) :=
      show (T.adjoint.comp T).adjoint = T.adjoint.comp T by simp
    rw [two_nsmul]
    exact (hgram R).sub ((hgram C).add (hgram C))
  · intro x
    rw [two_nsmul, sub_apply, add_apply, inner_sub_left, inner_add_left]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    have hx : (0 : ℝ) ≤ ‖R x‖ ^ 2 - (‖C x‖ ^ 2 + ‖C x‖ ^ 2) := by linarith [h x]
    have hc := Complex.zero_le_real.mpr hx
    push_cast at hc
    exact hc

end PEPSProofs.GaugeGrouping

namespace PEPSProofs.GaugeGrouping

variable {A : Type*} [SeminormedRing A] [NormOneClass A]

private def columnEnvelope (K u : ℝ) (cols : List (A × A × Bool)) : ℝ :=
  (2 * K) ^ (cols.countP fun col ↦ col.2.2) * (1 + K * u) ^ cols.length

private def headEnvelope (K u : ℝ) (special : Bool) : ℝ :=
  (if special then 2 * K else 1) * (1 + K * u)

omit [SeminormedRing A] [NormOneClass A] in
private theorem columnEnvelope_cons (K u : ℝ) (a : A × A × Bool) (as : List (A × A × Bool)) :
    columnEnvelope K u (a :: as) = headEnvelope K u a.2.2 * columnEnvelope K u as := by
  cases h : a.2.2 <;> simp [columnEnvelope, headEnvelope, h, pow_succ] <;> ring

/-- Telescoping a product of columns with at most the listed exceptional columns.
The factors on a normal column are bounded by one before perturbation. -/
theorem columnProduct_perturbation (K u : ℝ) (hK : 1 ≤ K) (hu : 0 ≤ u)
    (cols : List (A × A × Bool))
    (href : ∀ a ∈ cols, ‖a.1‖ ≤ if a.2.2 then K else 1)
    (hpert : ∀ a ∈ cols, ‖a.2.1 - a.1‖ ≤ K * u) :
    ‖(cols.map fun a ↦ a.2.1).prod - (cols.map Prod.fst).prod‖ ≤
      cols.length * (K * u) * (2 * K) ^ (cols.countP fun col ↦ col.2.2) *
        (1 + K * u) ^ cols.length := by
  have hScalar : 0 ≤ K * u := mul_nonneg (by linarith) hu
  have hBounds : ‖(cols.map fun a ↦ a.2.1).prod‖ ≤ columnEnvelope K u cols ∧
      ‖(cols.map fun a ↦ a.2.1).prod - (cols.map Prod.fst).prod‖ ≤
        cols.length * (K * u) * columnEnvelope K u cols := by
    induction cols with
    | nil => simp [columnEnvelope]
    | cons a as ih =>
      have hrefa := href a (by simp)
      have hperta := hpert a (by simp)
      obtain ⟨htail, hdiff⟩ := ih (fun b hb ↦ href b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hpert b (List.mem_cons_of_mem a hb))
      have hHead : 1 ≤ headEnvelope K u a.2.2 := by
        cases a.2.2 <;> simp [headEnvelope] <;> nlinarith
      have hRefHead : ‖a.1‖ ≤ headEnvelope K u a.2.2 := by
        cases h : a.2.2 <;> simp [headEnvelope, h] at hrefa ⊢ <;> nlinarith
      have hPertHead : ‖a.2.1‖ ≤ headEnvelope K u a.2.2 := by
        have h := norm_sub_norm_le a.2.1 a.1
        cases he : a.2.2 <;> simp [headEnvelope, he] at hrefa ⊢ <;> nlinarith
      let P := (as.map fun b ↦ b.2.1).prod
      let R := (as.map Prod.fst).prod
      let C := headEnvelope K u a.2.2
      let V := columnEnvelope K u as
      have hnonneg : 0 ≤ V := (norm_nonneg P).trans htail
      simp only [List.map_cons, List.prod_cons, columnEnvelope_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      refine ⟨(norm_mul_le _ _).trans
        (mul_le_mul hPertHead htail (norm_nonneg P) (by linarith)), ?_⟩
      change ‖a.2.1 * P - a.1 * R‖ ≤ (as.length + 1 : ℝ) * (K * u) * (C * V)
      have hsplit : a.2.1 * P - a.1 * R = (a.2.1 - a.1) * P + a.1 * (P - R) := by
        noncomm_ring
      rw [hsplit]
      calc
        _ ≤ ‖(a.2.1 - a.1) * P‖ + ‖a.1 * (P - R)‖ := norm_add_le _ _
        _ ≤ (K * u) * V + C * (as.length * (K * u) * V) :=
          add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul hperta htail (norm_nonneg P) hScalar))
            ((norm_mul_le _ _).trans
              (mul_le_mul hRefHead hdiff (norm_nonneg _) (by linarith)))
        _ ≤ C * ((K * u) * V) + C * (as.length * (K * u) * V) :=
          add_le_add (le_mul_of_one_le_left (mul_nonneg hScalar hnonneg) hHead) le_rfl
        _ = _ := by ring
  simpa only [columnEnvelope, mul_assoc] using hBounds.2

end PEPSProofs.GaugeGrouping
