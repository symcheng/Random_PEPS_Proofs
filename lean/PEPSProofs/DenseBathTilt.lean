import PEPSProofs.DenseBathRateCertificate
import PEPSProofs.ReadoutContourCountTorusTail

/-! The contour tail at the explicit dense-bath charges. The sum is over
connected supports in the periodic graph, with the seam correction included. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The spin and moment costs caused by the two opened seams. -/
def denseBathInflation (d s : ℝ) : ℝ :=
  denseBathSpin d ^ s * denseBathCavity d s ^ (12 : ℕ)

private theorem denseBath_cavity_ge_one {d s : ℝ} (hd : 8 < d) (hs : 0 ≤ s) :
    1 ≤ denseBathCavity d s := by
  have hd0 : 0 < d := by linarith
  have hInv {e : ℝ} (he : 8 < e) : 1 ≤ denseBathInverseEighth e := by
    have he0 : 0 < e := by linarith
    unfold denseBathInverseEighth
    apply Finset.one_le_prod₀
    intro j hj
    have hJ : ((j + 1 : ℕ) : ℝ) ≤ 8 := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hFactor : 0 < 1 - (j + 1 : ℕ) / e :=
      sub_pos.mpr ((div_lt_one he0).mpr (hJ.trans_lt he))
    exact (one_le_inv₀ hFactor).mpr (sub_le_self _ (by positivity))
  have hP : 1 ≤ denseBathPositiveEighth d := by
    unfold denseBathPositiveEighth
    exact Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)
  unfold denseBathCavity
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (hInv hd) (by positivity))
    (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hP (hInv (by linarith))) (by norm_num))

theorem denseBath_inflation_ge_one {d s : ℝ} (hd : 8 < d) (hs : 0 ≤ s) :
    1 ≤ denseBathInflation d s := by
  have hd0 : 0 < d := by linarith
  have hSpin : 1 ≤ denseBathSpin d := by
    unfold denseBathSpin
    exact Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)
  unfold denseBathInflation
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hSpin hs)
    (one_le_pow₀ (denseBath_cavity_ge_one hd hs))

/-- At the paper's (Dgemax(64,11k)) threshold, summing the dense
area, boundary and inflation charges over the actual torus supports has a
uniform geometric tail for all sufficiently large tori. -/
theorem denseBath_weighted_rootedTorusSupportTail {D k : ℕ} (hk : 0 < k)
    (hD : max 64 (11 * k) ≤ D) :
    let s := denseBathFraction D
    let x := denseBathArea D k s
    let t := denseBathEdge D s
    let H := denseBathInflation D s
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ)
          (sizes : Finset ℕ),
        L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
        ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
          H ^ ((n : ℝ) / L) * x ^ n * t ^ supportBoundaryCount (torusGraph L L) S.val ≤
        C * Real.exp (-1 / (128 * (k : ℝ) ^ 2)) ^ R := by
  intro s x t H
  have h64 : 64 ≤ D := (le_max_left _ _).trans hD
  have h64' : (64 : ℝ) ≤ D := by exact_mod_cast h64
  have hκ : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hRadius, hSmall⟩ := denseBath_radius_spec h64'
  have hs : 0 ≤ s := by linarith only [(denseBath_fraction_spec h64).1]
  have hH : 1 ≤ H := denseBath_inflation_ge_one (by linarith) hs
  have hρ : Real.exp (-1 / (128 * (k : ℝ) ^ 2)) < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hBase := denseBath_base_le_exp hk hD
  have hExp : Real.exp (-1 / (64 * (k : ℝ) ^ 2)) < Real.exp (-1 / (128 * (k : ℝ) ^ 2)) := by
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_pos_of_pos hκ]
  exact weighted_rootedTorusSupportTail_of_summable (denseBath_area_pos h64')
    (denseBath_edge_pos h64').le hRadius (hSmall.trans (by norm_num))
    (denseBath_summable_elementaryPolygonWeights hRadius.le hSmall) hH hρ
    (hBase.trans_lt hExp)

end PEPSProofs.ReadoutBorn
