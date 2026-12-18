import PEPSProofs.SignedLocalProductMinor
import PEPSProofs.SignedLocalProductRank

/-! On the conditional sign table in `thm:signedlocalproducts`, simultaneous
accuracy on the q² sampled entries forces two close permutation scores.
This step is deterministic, including when row or column samples repeat. -/

namespace PEPSProofs.SignedLocalProduct

open Equiv
open scoped Nat

noncomputable section

/-- The diagonal and off-diagonal squared norms are 17/16 and 1/2. -/
def tubeSlope : ℝ := Real.log (17 / 8) / 2

/-- The threshold B of the random minor estimate. -/
def minorThreshold (q : ℕ) (ε : ℝ) : ℝ :=
  tubeSlope⁻¹ * (Real.log (q ! : ℝ) +
    q * Real.log (((1 + ε) * Real.exp 1) / ((1 - ε) * Real.exp (-1))))

/-- Products of equal signs contribute one and opposite signs contribute
negative one to the inner product. -/
def signInner {t : ℕ} (x y : Fin t → Bool) : ℝ :=
  ∑ i, if x i = y i then 1 else -1

/-- For an estimator table of rank at most K and the paper's exponential
representation of Z, this implication applies to every sampled minor. -/
theorem accurate_minor_close_scores {K t : ℕ}
    (A : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) (hA : A.rank ≤ K)
    (Z : (Fin t → Bool) → (Fin t → Bool) → ℝ)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε' : ε < 1)
    (hZ : ∀ x y, ∃ e : ℝ, |e| ≤ 1 ∧ Z x y = C * Real.exp (tubeSlope * signInner x y + e))
    (x y : Fin (K+1) → Fin t → Bool)
    (hGood : ∀ i j, ‖A (x i) (y j) / (Z (x i) (y j) : ℂ) - 1‖ < ε) :
    ∃ π σ : Perm (Fin (K+1)), π ≠ σ ∧
      |(∑ i, signInner (x i) (y (π i))) - ∑ i, signInner (x i) (y (σ i))| ≤
        minorThreshold (K+1) ε := by
  have hh : 0 < tubeSlope := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ha : 0 < (1 - ε) * Real.exp (-1) := mul_pos (sub_pos.mpr hε') (Real.exp_pos _)
  have hb : 0 < (1 + ε) * Real.exp 1 := by positivity
  refine exists_close_scores (A.submatrix x y) (det_submatrix_eq_zero A hA x y)
    (fun i j ↦ signInner (x i) (y j)) ha hb hC hh ?_
  intro i j
  obtain ⟨e,he,hEq⟩ := hZ (x i) (y j)
  have h := hGood i j
  rw [hEq] at h
  exact accurate_entry_bounds hε hε' hC he h

end

end PEPSProofs.SignedLocalProduct
