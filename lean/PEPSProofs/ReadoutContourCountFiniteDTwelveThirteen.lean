import PEPSProofs.ReadoutDeletionFiniteRows
import PEPSProofs.ReadoutContourCountFiniteDLongCandidateBounds

/-! The original real support-tail and Gaussian readout consequences
of the contour bound at radius 739/2000. -/

open TNLean.PEPS (TorusVertex)

namespace PEPSProofs.ReadoutBorn

/-- The polygon estimate shared by the manuscript's D≥12 and D≥13 rows. -/
def ManuscriptReadoutContourBound : Prop :=
  Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
    elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000

private theorem edgeCharge_nonneg_of_four_lt {d : ℝ} (hd : 4 < d) : 0 ≤ edgeCharge d := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  have hc := cavityCharge_pos_of_four_lt hd
  have hc₂ := cavityCharge_pos_of_four_lt hd₂
  unfold edgeCharge spinCharge
  positivity

private theorem twelve_corner_rate :
    readoutAreaCharge 12 (23 / 100) * (1 + 35118 / 1000000) *
      max 1 (edgeCharge 12 / (739 / 2000)) ^ 2 < (99972 / 100000 : ℝ) := by
  have hEdge : (739 / 2000 : ℝ) < edgeCharge 12 := by
    apply lt_of_pow_lt_pow_left₀ 8 (edgeCharge_nonneg_of_four_lt (by norm_num))
    rw [edgeCharge_pow_eight (by norm_num)]
    norm_num [spinCharge, inverseFourth]
  rw [max_eq_right ((one_le_div (by norm_num)).mpr hEdge.le)]
  apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
  rw [mul_pow, mul_pow, pow_right_comm _ 2 8, div_pow,
    readoutAreaCharge_pow_eight (by norm_num), edgeCharge_pow_eight (by norm_num)]
  norm_num [spinCharge, inverseFourth, purity]

private theorem thirteen_corner_rate :
    readoutAreaCharge 13 (2 / 25) * (1 + 35118 / 1000000) *
      max 1 (edgeCharge 13 / (739 / 2000)) ^ 2 < (99756 / 100000 : ℝ) := by
  have hEdge : (739 / 2000 : ℝ) < edgeCharge 13 := by
    apply lt_of_pow_lt_pow_left₀ 8 (edgeCharge_nonneg_of_four_lt (by norm_num))
    rw [edgeCharge_pow_eight (by norm_num)]
    norm_num [spinCharge, inverseFourth]
  rw [max_eq_right ((one_le_div (by norm_num)).mpr hEdge.le)]
  apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
  rw [mul_pow, mul_pow, pow_right_comm _ 2 8, div_pow,
    readoutAreaCharge_pow_eight (by norm_num), edgeCharge_pow_eight (by norm_num)]
  norm_num [spinCharge, inverseFourth, purity]

private theorem finite_row_rate_mono {d d₀ q q₀ G θ : ℝ} (hd₀ : 4 < d₀) (hd : d₀ ≤ d)
    (hq : q₀ ≤ q) (hq' : q ≤ 1 / 2) (hG : G ≤ 35118 / 1000000)
    (hCorner : readoutAreaCharge d₀ q₀ * (1 + 35118 / 1000000) *
      max 1 (edgeCharge d₀ / (739 / 2000)) ^ 2 < θ) :
    readoutAreaCharge d q * (1 + G) * max 1 (edgeCharge d / (739 / 2000)) ^ 2 < θ := by
  have hd' : 4 < d := hd₀.trans_le hd
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  have hd₀₂ : 4 < d₀ ^ 2 := by nlinarith [sq_nonneg (d₀ - 4)]
  have hArea : 0 ≤ readoutAreaCharge d q := by
    unfold readoutAreaCharge
    positivity [cavityCharge_pos_of_four_lt hd₂]
  have hArea₀ : 0 ≤ readoutAreaCharge d₀ q₀ := by
    unfold readoutAreaCharge
    positivity [cavityCharge_pos_of_four_lt hd₀₂]
  have hDiv : edgeCharge d / (739 / 2000) ≤ edgeCharge d₀ / (739 / 2000) :=
    div_le_div_of_nonneg_right (edgeCharge_decreases hd₀ hd) (by norm_num)
  have hMax : max 1 (edgeCharge d / (739 / 2000)) ≤ max 1 (edgeCharge d₀ / (739 / 2000)) :=
    max_le_max le_rfl hDiv
  have hSq := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hMax 2
  calc
    _ ≤ readoutAreaCharge d q * (1 + 35118 / 1000000) * max 1 (edgeCharge d / (739 / 2000)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hG 1) hArea) (by positivity)
    _ ≤ readoutAreaCharge d₀ q₀ * (1 + 35118 / 1000000) * max 1 (edgeCharge d / (739 / 2000)) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (readoutAreaCharge_decreases hd₀ hd hq hq') (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity)
    _ < _ := hCorner

private theorem readoutFiniteTail_of_manuscript_rate {d q ρ : ℝ} (hd : 4 < d) (hρ : ρ < 1)
    (hContour : ManuscriptReadoutContourBound)
    (hRate : readoutAreaCharge d q * (1 + elementaryPolygonSeries (739 / 2000)) *
      max 1 (edgeCharge d / (739 / 2000)) ^ 2 < ρ) :
    ReadoutFiniteTail d q ρ := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  have hc₂ := cavityCharge_pos_of_four_lt hd₂
  have hSpin : 0 < spinCharge (d ^ 2) := by unfold spinCharge; positivity
  have hPurity : 0 < purity q := by unfold purity; nlinarith [sq_nonneg (q - 1 / 2)]
  have hArea : 0 < readoutAreaCharge d q := by unfold readoutAreaCharge; positivity
  have hEdge := edgeCharge_nonneg_of_four_lt hd
  have hH : 1 ≤ readoutFiniteSeamCharge d := by
    unfold readoutFiniteSeamCharge
    exact one_le_mul_of_one_le_of_one_le (deletion_spinCharge_one_le hd₀.le)
      (one_le_pow₀ (one_le_cavityCharge_of_large hd))
  exact weighted_rootedTorusSupportTail_of_summable hArea hEdge (by norm_num) (by norm_num)
    hContour.1 hH hρ hRate

/-- The actual connected torus support sums for the original D≥12 row. -/
theorem finiteD_twelve_tail_of_manuscriptContour {d q ρ : ℝ}
    (hd : 12 ≤ d) (hq : 23 / 100 ≤ q) (hq' : q ≤ 1 / 2)
    (hρ₀ : 99972 / 100000 < ρ) (hρ₁ : ρ < 1)
    (hContour : ManuscriptReadoutContourBound) : ReadoutFiniteTail d q ρ :=
  readoutFiniteTail_of_manuscript_rate (by linarith) hρ₁ hContour
    ((finite_row_rate_mono (by norm_num) hd hq hq' hContour.2 twelve_corner_rate).trans hρ₀)

/-- The actual connected torus support sums for the original D≥13 row. -/
theorem finiteD_thirteen_tail_of_manuscriptContour {d q ρ : ℝ}
    (hd : 13 ≤ d) (hq : 2 / 25 ≤ q) (hq' : q ≤ 1 / 2)
    (hρ₀ : 99756 / 100000 < ρ) (hρ₁ : ρ < 1)
    (hContour : ManuscriptReadoutContourBound) : ReadoutFiniteTail d q ρ :=
  readoutFiniteTail_of_manuscript_rate (by linarith) hρ₁ hContour
    ((finite_row_rate_mono (by norm_num) hd hq hq' hContour.2 thirteen_corner_rate).trans hρ₀)

private theorem finite_row_true_history (D : ℕ) (hD : 5 < D) {q ρ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hTail : ReadoutFiniteTail D q ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C * (1 - 2 * q) * ρ ^ R := by
  by_cases hh : q = 1 / 2
  · subst q
    refine ⟨1, zero_lt_one, ?_⟩
    intro L _ _ H v R _
    rw [torusStepError_half]
    norm_num
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  have hd : 4 < d := by omega
  exact finiteBond_torusStepError_uniform_of_sharpMoment d hd hq (lt_of_le_of_ne hq₁ hh) hρ hρ₁.le
    (torusWideSharpMomentBound_gaussian d hq.le (by linarith)) hTail

/-- The actual Gaussian true-history bound for the original D≥12 row,
given the shared manuscript polygon estimate. -/
theorem twelve_torusStepError_uniform_of_manuscriptContour (D : ℕ) (hD : 12 ≤ D) {q ρ : ℝ}
    (hq : 23 / 100 ≤ q) (hq₁ : q ≤ 1 / 2)
    (hρ₀ : 99972 / 100000 < ρ) (hρ₁ : ρ < 1)
    (hContour : ManuscriptReadoutContourBound) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C * (1 - 2 * q) * ρ ^ R :=
  finite_row_true_history D (by omega) (by linarith) hq₁ (by linarith) hρ₁
    (finiteD_twelve_tail_of_manuscriptContour (by exact_mod_cast hD) hq hq₁ hρ₀ hρ₁ hContour)

/-- The actual Gaussian true-history bound for the original D≥13 row,
given the shared manuscript polygon estimate. -/
theorem thirteen_torusStepError_uniform_of_manuscriptContour (D : ℕ) (hD : 13 ≤ D) {q ρ : ℝ}
    (hq : 2 / 25 ≤ q) (hq₁ : q ≤ 1 / 2)
    (hρ₀ : 99756 / 100000 < ρ) (hρ₁ : ρ < 1)
    (hContour : ManuscriptReadoutContourBound) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError D q H v R ≤ C * (1 - 2 * q) * ρ ^ R :=
  finite_row_true_history D (by omega) (by linarith) hq₁ (by linarith) hρ₁
    (finiteD_thirteen_tail_of_manuscriptContour (by exact_mod_cast hD) hq hq₁ hρ₀ hρ₁ hContour)

end PEPSProofs.ReadoutBorn
