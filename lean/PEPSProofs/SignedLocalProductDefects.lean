import Mathlib.Analysis.Complex.Basic

/-! Multilinear perturbation estimate for the tube in `app:separatortubes`.
Each nonempty defect set specifies the sites contributing a tensor difference.
Only assignments supported by the reference away from those sites contribute. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped Classical

variable {V J I : Type*} [Fintype V] [DecidableEq V]

private theorem prod_sub_eq_sum_defects {K : Type*} [CommRing K] (f g : V → K) :
    (∏ v, (f v + g v)) - ∏ v, g v =
      ∑ D ∈ univ.erase (∅ : Finset V), (∏ v ∈ D, f v) * ∏ v ∈ Dᶜ, g v := by
  rw [Fintype.prod_add, sum_erase_eq_sub (mem_univ ∅)]
  simp

variable [Fintype J]

private theorem sum_fixed_defect_bound (D : Finset V) (f g : J → V → ℂ) {δ : ℝ}
    (hf : ∀ j v, ‖f j v‖ ≤ δ) (hg : ∀ j v, ‖g j v‖ ≤ 1) :
    (∑ j, ‖(∏ v ∈ D, f j v) * ∏ v ∈ Dᶜ, g j v‖) ≤
      ((univ.filter (fun j ↦ ∀ v ∈ Dᶜ, g j v ≠ 0)).card : ℝ) * δ ^ D.card := by
  let S := univ.filter (fun j ↦ ∀ v ∈ Dᶜ, g j v ≠ 0)
  calc
    _ = ∑ j ∈ S, ‖(∏ v ∈ D, f j v) * ∏ v ∈ Dᶜ, g j v‖ := by
      refine (sum_subset (subset_univ _) fun j _ hj ↦ ?_).symm
      by_contra hne
      refine hj (mem_filter.mpr ⟨mem_univ j, fun v hv hz ↦ hne ?_⟩)
      rw [prod_eq_zero hv hz, mul_zero, norm_zero]
    _ ≤ ∑ _j ∈ S, δ ^ D.card := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [norm_mul]
      have hg' : ‖∏ v ∈ Dᶜ, g j v‖ ≤ 1 :=
        (Finset.norm_prod_le _ _).trans
          (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hg j v))
      refine (mul_le_of_le_one_right (norm_nonneg _) hg').trans ?_
      rw [← prod_const]
      exact (Finset.norm_prod_le _ _).trans
        (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hf j v))
    _ = _ := by simp [S]

/-- Bound a whole contraction by counting the assignments that survive away
from each defect set. The count allows two reference choices and one free
local index at every defect. No factor depending on `card J` is needed. -/
theorem sum_defect_bound [Fintype I] (lookup : J → V → I) (A R : V → I → ℂ) {δ : ℝ}
    (hd : 0 ≤ δ) (hR : ∀ v i, ‖R v i‖ ≤ 1) (hA : ∀ v i, ‖A v i - R v i‖ ≤ δ)
    (hcount : ∀ D : Finset V,
      (univ.filter (fun j ↦ ∀ v ∈ Dᶜ, R v (lookup j v) ≠ 0)).card ≤
        2 * Fintype.card I ^ D.card) :
    (∑ j, ‖(∏ v, A v (lookup j v)) - ∏ v, R v (lookup j v)‖) ≤
      2 * ((1 + Fintype.card I * δ) ^ Fintype.card V - 1) := by
  let f := fun j v ↦ A v (lookup j v) - R v (lookup j v)
  let g := fun j v ↦ R v (lookup j v)
  calc
    _ ≤ ∑ j, ∑ D ∈ univ.erase (∅ : Finset V), ‖(∏ v ∈ D, f j v) * ∏ v ∈ Dᶜ, g j v‖ := by
      refine sum_le_sum fun j _ ↦ ?_
      have he := prod_sub_eq_sum_defects (f j) (g j)
      simp only [f, g, sub_add_cancel] at he
      rw [he]
      exact norm_sum_le _ _
    _ ≤ ∑ D ∈ univ.erase (∅ : Finset V), 2 * (Fintype.card I * δ) ^ D.card := by
      rw [sum_comm]
      refine sum_le_sum fun D _ ↦ ?_
      refine (sum_fixed_defect_bound D f g (δ := δ) (fun j v ↦ hA v _) (fun j v ↦ hR v _)).trans ?_
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd _)
      exact_mod_cast hcount D
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simpa only [prod_const, card_univ, one_pow, mul_one, add_comm] using
        (prod_sub_eq_sum_defects (fun _ : V ↦ Fintype.card I * δ) (fun _ ↦ 1)).symm

end PEPSProofs.SignedLocalProduct
