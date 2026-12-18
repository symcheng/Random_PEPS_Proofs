import Mathlib.Analysis.CStarAlgebra.Matrix
import PEPSProofs.SignedLocalProductTemplate

/-! Reference maps in the tube construction of `app:separatortubes`.
The input is a boundary string, and the output records that string and
any active internal label. The entry formula is an explicit hypothesis
on the contraction, so these lemmas are independent of the layout. -/

namespace PEPSProofs.SignedLocalProduct

open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {B S P : Type*} [Fintype S] [DecidableEq P]
  {encode : B × S → P} {w : B → S → ℂ} {V : Matrix P B ℂ}

private theorem encoded_row [DecidableEq B]
    (hinj : Set.InjOn encode {x | w x.1 x.2 ≠ 0})
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w b s else 0)
    {b : B} {s : S} (hw : w b s ≠ 0) (c : B) :
    V (encode (b, s)) c = if c = b then w b s else 0 := by
  classical
  rw [hV]
  have h (t : S) : (if encode (c, t) = encode (b, s) then w c t else 0) =
      if (c, t) = (b, s) then w c t else 0 := by
    by_cases ht : w c t = 0
    · simp [ht]
    exact if_congr ⟨hinj (x₁ := (c, t)) (x₂ := (b, s)) ht hw, congrArg encode⟩ rfl rfl
  simp_rw [h, Prod.mk.injEq, ite_and, sum_ite_irrel]
  by_cases hc : c = b <;> simp [hc]

variable [Fintype P]

/-- Distinct active labels give orthogonal columns. Inputs with all
weights zero are allowed, as on a right cap with a nonzero frontier. -/
theorem weighted_copy_gram [DecidableEq B]
    (hinj : Set.InjOn encode {x | w x.1 x.2 ≠ 0})
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w b s else 0) :
    Vᴴ * V = diagonal (fun b ↦ ((∑ s, ‖w b s‖ ^ 2 : ℝ) : ℂ)) := by
  ext b c
  rw [mul_apply, diagonal_apply]
  conv_lhs =>
    arg 2
    ext p
    lhs
    rw [conjTranspose_apply, hV, star_sum]
  simp_rw [sum_mul, apply_ite star, star_zero, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Complex.ofReal_sum, ite_sum_zero]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hs : w b s = 0
  · simp [hs]
  rw [encoded_row hinj hV hs, mul_ite, mul_zero, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_pow]
  exact if_congr eq_comm rfl rfl

variable [Fintype B]

/-- Quadratic form of the reference Gram, including zero columns. -/
theorem weighted_copy_norm_sq
    (hinj : Set.InjOn encode {x | w x.1 x.2 ≠ 0})
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w b s else 0)
    (u : B → ℂ) :
    ∑ p, ‖(V *ᵥ u) p‖ ^ 2 = ∑ b, (∑ s, ‖w b s‖ ^ 2) * ‖u b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  change star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = _
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, weighted_copy_gram hinj hV, dotProduct]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm]

/-- Uniform column mass bound for a cap or single-column map.
The norm on matrices here is the Euclidean operator norm. -/
theorem weighted_copy_opNorm_le [DecidableEq B]
    (hinj : Set.InjOn encode {x | w x.1 x.2 ≠ 0})
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w b s else 0)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, ∑ s, ‖w b s‖ ^ 2 ≤ C ^ 2) :
    ‖V‖ ≤ C := by
  apply le_of_sq_le_sq _ hC
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, weighted_copy_gram hinj hV, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg C)).mpr fun b ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun s _ ↦ sq_nonneg _)]
  exact hw b

omit [Fintype B] in
/-- Appending the same vector to all boundary strings gives a scalar Gram. -/
theorem copy_gram [DecidableEq B] (encode : B × S ↪ P) (w : S → ℂ)
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w s else 0) :
    Vᴴ * V = ((∑ s, ‖w s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
  rw [smul_one_eq_diagonal]
  exact weighted_copy_gram (w := fun _ ↦ w) encode.injective.injOn hV

theorem copy_norm_sq (encode : B × S ↪ P) (w : S → ℂ)
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w s else 0)
    (u : B → ℂ) :
    ∑ p, ‖(V *ᵥ u) p‖ ^ 2 = (∑ s, ‖w s‖ ^ 2) * ∑ b, ‖u b‖ ^ 2 := by
  rw [mul_sum]
  exact weighted_copy_norm_sq (w := fun _ ↦ w) encode.injective.injOn hV u

omit [Fintype B] in
/-- The exact Gram of the reference tube after contracting the internal wire. -/
theorem reference_copy_gram [DecidableEq B] (encode : B × Fin 2 ↪ P) (a c : Bool)
    (hV : ∀ p b, V p b = ∑ s : Fin 2, if encode (b, s) = p then
      template true a (wireIndex true s) * template false c (wireIndex false s) else 0) :
    Vᴴ * V = Complex.ofReal (if a = c then 17 / 16 else 1 / 2) • (1 : Matrix B B ℂ) := by
  rw [← template_pair_norm a c]
  exact copy_gram encode _ hV

theorem reference_copy_norm_sq (encode : B × Fin 2 ↪ P) (a c : Bool)
    (hV : ∀ p b, V p b = ∑ s : Fin 2, if encode (b, s) = p then
      template true a (wireIndex true s) * template false c (wireIndex false s) else 0)
    (u : B → ℂ) :
    ∑ p, ‖(V *ᵥ u) p‖ ^ 2 = (if a = c then (17 / 16 : ℝ) else 1 / 2) *
      ∑ b, ‖u b‖ ^ 2 := by
  rw [← template_pair_norm a c]
  exact copy_norm_sq encode _ hV u

/-- A cap or ordinary column copies the allowed inputs with norm one.
The witness rules out a map that kills every input. -/
theorem masked_copy_opNorm_eq_one [DecidableEq B] (encode : B → P)
    (keep : B → Prop) [DecidablePred keep] (hinj : Set.InjOn encode {b | keep b})
    (hne : ∃ b, keep b)
    (hV : ∀ p b, V p b = if keep b ∧ encode b = p then 1 else 0) :
    ‖V‖ = 1 := by
  let w : B → Unit → ℂ := fun b _ ↦ if keep b then 1 else 0
  let E : B × Unit → P := fun x ↦ encode x.1
  have hi : Set.InjOn E {x | w x.1 x.2 ≠ 0} := by
    rintro ⟨b, _⟩ hb ⟨c, _⟩ hc he
    simp [w] at hb hc
    exact Prod.ext (hinj hb hc he) rfl
  have hv (p b) : V p b = ∑ s, if E (b, s) = p then w b s else 0 := by
    rw [hV]
    by_cases hb : keep b <;> simp [w, E, hb]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, weighted_copy_gram hi hv, l2_opNorm_diagonal,
    one_pow]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_) ?_
  · by_cases hb : keep b <;> simp [w, hb]
  · obtain ⟨b, hb⟩ := hne
    refine le_trans ?_ (norm_le_pi_norm (fun c ↦ ((∑ s, ‖w c s‖ ^ 2 : ℝ) : ℂ)) b)
    simp [w, hb]

/-- Endpoint columns can branch on a binary wire. At the receiving end
a forbidden branch can be represented by weight zero. -/
theorem binary_copy_opNorm_le_two [DecidableEq B]
    {encode : B × Fin 2 → P} {w : B → Fin 2 → ℂ}
    (hinj : Set.InjOn encode {x | w x.1 x.2 ≠ 0})
    (hV : ∀ p b, V p b = ∑ s, if encode (b, s) = p then w b s else 0)
    (hw : ∀ b s, ‖w b s‖ ≤ 1) :
    ‖V‖ ≤ 2 := by
  refine weighted_copy_opNorm_le hinj hV (by norm_num) fun b ↦ ?_
  calc
    _ ≤ ∑ _ : Fin 2, (1 : ℝ) ^ 2 :=
      sum_le_sum fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw b s) _
    _ ≤ _ := by norm_num

end PEPSProofs.SignedLocalProduct
