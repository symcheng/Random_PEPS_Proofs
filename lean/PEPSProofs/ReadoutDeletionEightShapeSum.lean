import Mathlib.Analysis.MeanInequalities
import PEPSProofs.ReadoutDeletionNearHalfStep

/-! Combine the three normalized shape laws in the fully traced (D=6) row.
The counting inputs and the pointwise window majorant are independent. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Finite Hölder for a weighted geometric mean of nonnegative masses.
Using a positive common mass bound also covers empty shape classes. -/
theorem sum_geometricMean_le_of_sum_le
    {I A : Type*} [Fintype I] [Fintype A] (exponent : I → ℝ)
    (hexponent : ∀ i, 0 ≤ exponent i) (hsum : ∑ i, exponent i = 1)
    (mass : I → A → ℝ) (hmass : ∀ i a, 0 ≤ mass i a)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ i, ∑ a, mass i a ≤ M) :
    ∑ a, ∏ i, mass i a ^ exponent i ≤ M := by
  let normalized (i : I) (a : A) := mass i a / M
  have hNormalized (i : I) : ∑ a, normalized i a ≤ 1 := by
    simp only [normalized, ← Finset.sum_div]
    exact (div_le_one hM).2 (hbound i)
  have hGM : (∑ a, ∏ i, normalized i a ^ exponent i) ≤ 1 := calc
    _ ≤ ∑ a, ∑ i, exponent i * normalized i a :=
      Finset.sum_le_sum fun a _ ↦ Real.geom_mean_le_arith_mean_weighted
        Finset.univ exponent (fun i ↦ normalized i a) (fun i _ ↦ hexponent i)
        hsum (fun i _ ↦ div_nonneg (hmass i a) hM.le)
    _ = ∑ i, exponent i * ∑ a, normalized i a := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i, exponent i := Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hexponent i) (hNormalized i)
    _ = 1 := hsum
  have hScale (a : A) : ∏ i, mass i a ^ exponent i =
      M * ∏ i, normalized i a ^ exponent i := by
    simp only [normalized, Real.div_rpow (hmass _ a) hM.le,
      Finset.prod_div_distrib, ← Real.rpow_sum_of_pos hM, hsum, Real.rpow_one]
    field_simp [hM.ne']
  simp_rw [hScale, ← Finset.mul_sum]
  exact mul_le_of_le_one_right hM.le hGM

/-- The contour, (2\times2)-tile, and (2\times3)-tile interpolation weights. -/
def readoutEightShapeExponent : Fin 3 → ℝ := ![407 / 1000, 208 / 1000, 385 / 1000]

theorem readoutEightShapeExponent_nonneg (i : Fin 3) : 0 ≤ readoutEightShapeExponent i := by
  fin_cases i <;> norm_num [readoutEightShapeExponent]

theorem readoutEightShapeExponent_sum : ∑ i, readoutEightShapeExponent i = 1 := by
  norm_num [readoutEightShapeExponent, Fin.sum_univ_succ]

/-- Inputs from the contour and tile counting arguments. The common constants
can be obtained by taking the maximum of their positive prefactors and seam
losses. The polynomial prefactor comes from the contour count. -/
structure ReadoutEightShapeCounts where
  seam : ℝ
  seam_one_le : 1 ≤ seam
  prefactor : ℝ
  prefactor_pos : 0 < prefactor
  mass : ∀ (L : ℕ) [NeZero L], Fin 3 → TorusVertex L L → Finset (TorusVertex L L) → ℝ
  nonnegative : ∀ (L : ℕ) [NeZero L] (i : Fin 3) (v : TorusVertex L L)
    (S : Finset (TorusVertex L L)), 0 ≤ mass L i v S
  mass_sum : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
    ∀ (i : Fin 3) (v : TorusVertex L L) (n : ℕ),
      ∑ S : RootedTorusSupport v n, mass L i v S.val ≤
        prefactor * (contourPrefactor n * (seam ^ ((L : ℝ)⁻¹)) ^ n)

/-- A pointwise shape bound gives the size sum required by the near-half step. -/
theorem ReadoutEightShapeCounts.size_bound (counts : ReadoutEightShapeCounts)
    {C H : ℝ} (hC : 0 < C) (hH : 1 ≤ H)
    (weight : ∀ (L : ℕ) [NeZero L], TorusVertex L L → Finset (TorusVertex L L) → ℝ)
    (hmajorant : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L →
      ∀ (v : TorusVertex L L) (n : ℕ) (S : RootedTorusSupport v n),
        weight L v S.val ≤ C * ((990025 / 1000000) * H ^ ((L : ℝ)⁻¹)) ^ n *
          ∏ i, counts.mass L i v S.val ^ readoutEightShapeExponent i)
    (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hL : 4 ≤ L)
    (v : TorusVertex L L) (n : ℕ) :
    ∑ S : RootedTorusSupport v n, weight L v S.val ≤
      (C * counts.prefactor) *
        (contourPrefactor n * ((990025 / 1000000) * (H * counts.seam) ^ ((L : ℝ)⁻¹)) ^ n) := by
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hSeam : 0 < counts.seam := zero_lt_one.trans_le counts.seam_one_le
  have hPoly : 0 < contourPrefactor n := by unfold contourPrefactor; positivity
  have hSum := sum_geometricMean_le_of_sum_le readoutEightShapeExponent
    readoutEightShapeExponent_nonneg readoutEightShapeExponent_sum
    (fun i (S : RootedTorusSupport v n) ↦ counts.mass L i v S.val)
    (fun i S ↦ counts.nonnegative L i v S.val)
    (by
      exact mul_pos counts.prefactor_pos
        (mul_pos hPoly (pow_pos (Real.rpow_pos_of_pos hSeam _) _)))
    (fun i ↦ counts.mass_sum L hL i v n)
  calc
    _ ≤ ∑ S : RootedTorusSupport v n, C * ((990025 / 1000000) * H ^ ((L : ℝ)⁻¹)) ^ n *
          ∏ i, counts.mass L i v S.val ^ readoutEightShapeExponent i :=
      Finset.sum_le_sum fun S _ ↦ hmajorant L hL v n S
    _ ≤ (C * ((990025 / 1000000) * H ^ ((L : ℝ)⁻¹)) ^ n) *
        (counts.prefactor * (contourPrefactor n * (counts.seam ^ ((L : ℝ)⁻¹)) ^ n)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hHpos.le hSeam.le, ← mul_assoc (990025 / 1000000 : ℝ), mul_pow]
      ring

end PEPSProofs.ReadoutBorn
