import PEPSProofs.SignedLocalProductDefectCost
import PEPSProofs.SignedLocalProductDefects
import PEPSProofs.SignedLocalProductRectangle
import PEPSProofs.SignedLocalProductSchur

/-! Operator perturbation for the entire rectangle in `app:separatortubes`.
Expand by sets of defects before summing over internal assignments. The same
estimate then applies with either the physical or the boundary index fixed. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped Classical

private theorem rectangle_sum_bound {r t : ℕ} {J : Type} [Fintype J]
    (ht : 1 ≤ t) (A : TubeArray r) (a c : Bool)
    (hA : ∀ p, ∑ i, ‖A p i - referenceArray r a c p i‖ ^ 2 ≤
      tubeRadius (1 / 100000) r t ^ 2)
    (lookup : J × TubeInternal r → TubePos r → TubeIndex)
    (hcount : ∀ D : Finset (TubePos r),
      (univ.filter (fun j ↦ ∀ p ∈ Dᶜ, referenceArray r a c p (lookup j p) ≠ 0)).card ≤
        2 * Fintype.card TubeIndex ^ D.card) :
    (∑ j : J, ‖(∑ q, ∏ p, A p (lookup (j, q) p)) -
      ∑ q, ∏ p, referenceArray r a c p (lookup (j, q) p)‖) ≤ (1 / (10 * (t : ℝ))) / 8 := by
  have hδ : 0 ≤ tubeRadius (1 / 100000) r t := (tubeRadius_pos (by norm_num) r t).le
  have hd (p : TubePos r) (i : TubeIndex) :
      ‖A p i - referenceArray r a c p i‖ ≤ tubeRadius (1 / 100000) r t := by
    refine le_of_sq_le_sq ?_ hδ
    exact (single_le_sum (f := fun j ↦ ‖A p j - referenceArray r a c p j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans (hA p)
  have h := sum_defect_bound lookup A (referenceArray r a c) hδ
    (fun p i ↦ norm_referenceEntry_le_one r p.1 p.2 a c i) hd hcount
  have hI : Fintype.card TubeIndex = 32 := by norm_num [TubeIndex]
  have hP : Fintype.card (TubePos r) = 5 * (2 * r + 6) := by
    simp [TubePos, Nat.mul_comm]
  rw [Fintype.sum_prod_type, hI, hP, Nat.cast_ofNat] at h
  refine le_trans ?_ (h.trans (defect_cost r t ht))
  refine sum_le_sum fun j _ ↦ ?_
  rw [← sum_sub_distrib]
  exact norm_sum_le _ _

/-- Counting the assignments compatible with each set of unperturbed
sites controls the operator error by one eighth of the Gram tolerance. -/
theorem rectangle_operator_bound {r t : ℕ} (ht : 1 ≤ t) (A : TubeArray r) (a c : Bool)
    (hA : ∀ p, ∑ i, ‖A p i - referenceArray r a c p i‖ ^ 2 ≤
      tubeRadius (1 / 100000) r t ^ 2)
    (hrow : ∀ (σ : TubePhysical r) (D : Finset (TubePos r)),
      (univ.filter (fun j : TubeInput r × TubeInternal r ↦
        ∀ p ∈ Dᶜ, referenceArray r a c p (tubeIndex p σ j.1 j.2) ≠ 0)).card ≤
          2 * Fintype.card TubeIndex ^ D.card)
    (hcol : ∀ (b : TubeInput r) (D : Finset (TubePos r)),
      (univ.filter (fun j : TubePhysical r × TubeInternal r ↦
        ∀ p ∈ Dᶜ, referenceArray r a c p (tubeIndex p j.1 b j.2) ≠ 0)).card ≤
          2 * Fintype.card TubeIndex ^ D.card) :
    ‖(rectangleMatrix A).toEuclideanLin.toContinuousLinearMap -
      (rectangleMatrix (referenceArray r a c)).toEuclideanLin.toContinuousLinearMap‖ ≤
        (1 / (10 * (t : ℝ))) / 8 := by
  have h := matrix_schur_bound (rectangleMatrix A - rectangleMatrix (referenceArray r a c))
    (C := (1 / (10 * (t : ℝ))) / 8) (by positivity)
    (fun σ ↦ rectangle_sum_bound (J := TubeInput r) ht A a c hA
      (fun j p ↦ tubeIndex p σ j.1 j.2) (hrow σ))
    (fun b ↦ rectangle_sum_bound (J := TubePhysical r) ht A a c hA
      (fun j p ↦ tubeIndex p j.1 b j.2) (hcol b))
  rw [map_sub, map_sub] at h
  exact h

end PEPSProofs.SignedLocalProduct
