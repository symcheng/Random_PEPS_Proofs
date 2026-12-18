import PEPSProofs.SignedLocalProductIsometry
import PEPSProofs.SignedLocalProductUnique

/-! The reference tube of `app:separatortubes`. Contracting the actual
rectangle leaves just the two endpoint factors on each wire assignment. -/

namespace PEPSProofs.SignedLocalProduct

open Finset Matrix

variable {r : ℕ}

/-- All sites except the two endpoints have weight one on this assignment. -/
theorem reference_prod_encoded (a c : Bool) (b : TubeInput r) (s : Fin 2) :
    (∏ p, referenceArray r a c p
      (tubeIndex p (tubeEncode r (b, s)) b (referenceInside b s))) =
      template true a (wireIndex true s) * template false c (wireIndex false s) := by
  let left : TubePos r := (⟨2, by omega⟩, 2)
  let right : TubePos r := (⟨2 * r + 6 - 3, by omega⟩, 2)
  have hl (p : TubePos r) : (p.1.val, p.2.val) = (2, 2) ↔ p = left := by
    simp [Prod.ext_iff, Fin.ext_iff, left]
  have hr (p : TubePos r) : (p.1.val, p.2.val) = (2 * r + 6 - 3, 2) ↔ p = right := by
    simp [Prod.ext_iff, Fin.ext_iff, right]
  have hne : right ≠ left := by simp [right, left, Fin.ext_iff]
  simp_rw [referenceArray, referenceEntry_encoded, hl, hr]
  rw [← mul_prod_erase _ _ (mem_univ left),
    prod_eq_single_of_mem right (mem_erase.mpr ⟨hne, mem_univ _⟩)]
  · simp [hne]
  · exact fun p hp hpr ↦ by simp [(mem_erase.mp hp).1, hpr]

/-- The full internal sum has just the two encoded rows for each input.
The bit read at the left endpoint inverts the chosen internal assignment. -/
theorem reference_matrix_apply (r : ℕ) (a c : Bool) (σ : TubePhysical r) (b : TubeInput r) :
    rectangleMatrix (referenceArray r a c) σ b = ∑ s : Fin 2,
      if tubeEncode r (b, s) = σ then
        template true a (wireIndex true s) * template false c (wireIndex false s) else 0 := by
  rw [rectangleMatrix_apply]
  have hinv : Function.LeftInverse wireBit (referenceInside b) := wireBit_referenceInside b
  have support {q : TubeInternal r} (h : (∏ p, referenceArray r a c p (tubeIndex p σ b q)) ≠ 0) :=
    reference_unique fun p ↦ prod_ne_zero_iff.mp h p (mem_univ p)
  symm
  refine Fintype.sum_of_injective (referenceInside b) hinv.injective _ _ ?_ ?_
  · intro q hq
    by_contra h
    exact hq ⟨wireBit q, (support h).1.symm⟩
  · intro s
    split
    · subst σ
      exact (reference_prod_encoded a c b s).symm
    · rename_i hs
      symm
      by_contra h
      exact hs (by simpa only [wireBit_referenceInside] using (support h).2.symm)

/-- The Gram identity for the concrete five-row tube, with no entry hypotheses. -/
theorem reference_gram (r : ℕ) (a c : Bool) :
    (rectangleMatrix (referenceArray r a c))ᴴ * rectangleMatrix (referenceArray r a c) =
      Complex.ofReal (if a = c then 17 / 16 else 1 / 2) •
        (1 : Matrix (TubeInput r) (TubeInput r) ℂ) := by
  exact reference_copy_gram (tubeEncode r) a c (reference_matrix_apply r a c)

/-- Squared norm of the reference contraction on any boundary vector. -/
theorem reference_norm_sq (r : ℕ) (a c : Bool) (u : TubeInput r → ℂ) :
    (∑ p, ‖(rectangleMatrix (referenceArray r a c) *ᵥ u) p‖ ^ 2) =
      (if a = c then (17 / 16 : ℝ) else 1 / 2) * ∑ b, ‖u b‖ ^ 2 := by
  exact reference_copy_norm_sq (tubeEncode r) a c (reference_matrix_apply r a c) u

end PEPSProofs.SignedLocalProduct
