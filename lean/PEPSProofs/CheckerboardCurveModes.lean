import PEPSProofs.CheckerboardWardInverse

/-! Algebraic parts of fd:eq:checker6spectral. In the diagonal
sector the comparison starts at the coefficients after the two gamma
integrations by parts. The identities giving those coefficients and
the separation of the sectors are separate analytic steps. -/

open Finset
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {v : I → ℝ} {k : ℝ}

theorem cbCurve_probability (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) :
    (∀ i, v i ≤ 1) ∧ (∑ i, v i ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
  have h (i : I) : v i ≤ 1 :=
    (single_le_sum (fun j _ ↦ hv j) (mem_univ i)).trans_eq ht
  refine ⟨h, sum_nonneg (fun i _ ↦ sq_nonneg _), le_trans ?_ ht.le⟩
  exact sum_le_sum fun i _ ↦ pow_le_of_le_one (hv i) (h i) (by decide)

/-- The two squares with weights x and 1-x control the mixed term
even for k = 3. Their extra linear term disappears under centering. -/
theorem cbCurve_diagonal_coordinate (hk : 3 ≤ k) {x P : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hp : P ∈ Set.Icc (0 : ℝ) 1) (h d : ℝ) :
    0 ≤ (6 * k + 6 * (1 + P)) * (x * d ^ 2) - 20 * (x ^ 2 * d ^ 2) +
      24 * h * (x ^ 2 * d) - (12 * k + 4 + 12 * P) * h * (x * d) +
      (8 * k + 4 * P) * h ^ 2 * x - 4 * h ^ 2 * x ^ 2 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hp0, hp1⟩ := hp
  let e := d - h
  have h₁ : 0 ≤ 2 * k - 4 + 2 * (1 - P) := by linarith
  have h₂ : 0 ≤ 6 * k - 18 + 20 * (1 - x) + 6 * P := by linarith
  have h₃ : 0 ≤ 1 - x := by linarith
  calc
    _ ≤ x * ((2 * k - 4 + 2 * (1 - P)) * h ^ 2 +
        (6 * k - 18 + 20 * (1 - x) + 6 * P) * e ^ 2 +
        4 * (x * (h - e) ^ 2 + (1 - x) * (h + e) ^ 2)) := by positivity
    _ = _ := by unfold e; ring

def cbCurveDiagonal (k : ℝ) (v d : I → ℝ) :=
  let P := ∑ i, v i ^ 2
  let h := ∑ i, v i * d i
  let u := ∑ i, v i * d i ^ 2
  let b := ∑ i, v i ^ 2 * d i
  let q := ∑ i, v i ^ 2 * d i ^ 2
  let s₂ := ∑ i, d i ^ 2
  s₂ + ((1 + P) * s₂ - 6 * u + 4 * h ^ 2) / k +
    (-6 * (1 + P) * u + 20 * q - 24 * h * b + (4 + 12 * P) * h ^ 2) / k ^ 2

def cbCurveSpectralFactor (k P : ℝ) := 1 - 1 / k ^ 2 + (k - 1) * P / k ^ 2

theorem cbCurve_diagonal (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (d : I → ℝ) :
    (1 - 1 / k) * cbCurveDiagonal k v d ≤
      cbCurveSpectralFactor k (∑ i, v i ^ 2) * ∑ i, d i ^ 2 := by
  let h := ∑ i, v i * d i
  obtain ⟨h1, hP⟩ := cbCurve_probability hv ht
  have H := sum_nonneg (s := univ) fun i _ ↦
    cbCurve_diagonal_coordinate hk ⟨hv i, h1 i⟩ hP h (d i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ht, h] at H
  have hk0 : 0 < k := by linarith
  have hk1 : 0 ≤ k - 1 := by linarith
  unfold cbCurveDiagonal cbCurveSpectralFactor
  dsimp only
  field_simp
  linear_combination (k - 1) * H

theorem cbCurve_offdiag [DecidableEq I] (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i)
    (ht : ∑ i, v i = 1) {i j : I} (hij : i ≠ j) :
    cbCurveSpectralFactor k ((∑ l, v l ^ 2) - 2 * v i - 2 * v j +
      2 * v i * v j / (k + 1)) ≤
      cbCurveSpectralFactor k (∑ l ∈ (univ.erase i).erase j, v l ^ 2) := by
  have hu := (cbCurve_probability hv ht).1
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have h : (∑ l, v l ^ 2) = (∑ l ∈ (univ.erase i).erase j, v l ^ 2) + v j ^ 2 + v i ^ 2 := by
    rw [sum_erase_add _ _ hj, sum_erase_add _ _ (mem_univ i)]
  have ht' : 2 * v i * v j / (k + 1) ≤ 2 * v i * v j :=
    div_le_self (mul_nonneg (by linarith [hv i]) (hv j)) (by linarith)
  unfold cbCurveSpectralFactor
  have hk' : 0 ≤ k - 1 := by linarith
  rw [h]
  gcongr
  nlinarith [mul_nonneg (hv i) (sub_nonneg.mpr (hu i)),
    mul_nonneg (hv j) (sub_nonneg.mpr (hu j)), sq_nonneg (v i - v j)]

end PEPSProofs.ReadoutBorn
