import PEPSProofs.DenseBathSupportWeight
import PEPSProofs.CheckerboardContour
import PEPSProofs.CheckerboardLeafCount

/-! Independent measured sites force a stronger packing bound than the
general box profile. The radius 46/125 suffices at bond dimension 15
for every physical dimension p ≥ 2, and at dimensions 6–14 with more rows. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped Topology

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Count the four edges at each measured site in a support. Each edge
either leaves the support or hits one of the at most four ports of a
traced site. No periodicity or density of the measured set is needed. -/
theorem checkerboard_densePacking {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    {K : Finset (TorusVertex L L)} (hK : ∀ u ∈ K, ∀ w ∈ K, ¬(torusGraph L L).Adj u w) :
    DenseBathPacking (Real.sqrt 2) (1 / 8) K := by
  intro S
  let G := torusGraph L L
  let T := S \ K
  have hc := (checkerboard_leafCount hK S).2.2
  have hn : 4 * S.card ≤ supportBoundaryCount G S + 8 * T.card := by
    rw [Nat.add_comm]
    exact (Nat.le_add_right _ _).trans hc
  have hr : 4 * (S.card : ℝ) ≤ supportBoundaryCount G S + 8 * (T.card : ℝ) := by exact_mod_cast hn
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hr]

private theorem spin_bounds {d e : ℝ} (hd : 0 < d) (he : d ≤ e) :
    0 < CheckerboardGauge.charge e ∧ CheckerboardGauge.charge e ≤ CheckerboardGauge.charge d := by
  exact ⟨zero_lt_one.trans_le (CheckerboardGauge.charge_ge_one (hd.trans_le he)),
    CheckerboardGauge.charge_antitone hd he⟩

/-- The eighth power clears all area exponents. One cavity
contributes the fourth power of its two-row price. -/
private def cavityPower (q : ℕ) (d : ℝ) := RowPair.price q d ^ 4

private theorem cavity_power {d : ℝ} (hd : 5 < d) (q : ℕ) :
    RowPair.cavity q d ^ (8 : ℕ) = cavityPower q d := by
  rw [RowPair.cavity, show 8 = 2 * 4 by rfl, pow_mul,
    Real.sq_sqrt (zero_le_one.trans (RowPair.price_ge_one hd q)), cavityPower]

/-- Sufficient physical dimension for the contour estimate when D ≥ 6.
Above the last finite case the same two-row bound works uniformly. -/
def checkerboardContourRows : ℕ → ℕ
  | 6 => 54076883
  | 7 => 561239
  | 8 => 21488
  | 9 => 1778
  | 10 => 247
  | 11 => 52
  | 12 => 16
  | 13 => 7
  | 14 => 4
  | _ => 2

theorem checkerboardContourRows_ge_two (D : ℕ) : 2 ≤ checkerboardContourRows D := by
  unfold checkerboardContourRows
  split <;> decide

private theorem area_power {d : ℝ} (hd : 5 < d) (q : ℕ) (hq : 2 ≤ q) :
    denseBathPackedArea .gauged d (Real.sqrt 2) 1 q ^ (8 : ℕ) =
      ((q : ℝ) ^ 2)⁻¹ * CheckerboardGauge.charge d ^ 4 * cavityPower q (d ^ 2) := by
  have hd₀ : 0 < d := by linarith
  have hSpin := (spin_bounds hd₀ le_rfl).1
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [denseBathPackedArea, DenseBathSpinRule.bulk, DenseBathSpinRule.cavity, Real.sq_sqrt (by norm_num), mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hq'.le, ← Real.rpow_mul_natCast hSpin.le,
    cavity_power (by nlinarith) q, show -1 / (2 * 2 : ℝ) * (8 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hq'.le, Real.rpow_natCast,
    show (1 / 2 : ℝ) * (8 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

private theorem edge_power {d : ℝ} (hd : 5 < d) (q : ℕ) (hq : 2 ≤ q) :
    denseBathPackedEdge .gauged d 1 (1 / 8) q ^ (16 : ℕ) =
      (q : ℝ) * (d ^ 8)⁻¹ * cavityPower q d * cavityPower q (d ^ 2) := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 5 < d ^ 2 := by nlinarith
  have hC := zero_le_one.trans (RowPair.cavity_ge_one hd q)
  have hC₂ := zero_le_one.trans (RowPair.cavity_ge_one hd₂ q)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [denseBathPackedEdge, DenseBathSpinRule.edge, DenseBathSpinRule.cavity, Real.one_rpow, mul_one, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hq'.le, ← Real.rpow_mul_natCast hd₀.le,
    ← Real.rpow_mul_natCast hC, ← Real.rpow_mul_natCast hC₂,
    show (1 * (1 / 8) / 2 : ℝ) * (16 : ℕ) = 1 by norm_num, Real.rpow_one,
    show (-1 / 2 : ℝ) * (16 : ℕ) = -((8 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hd₀.le, Real.rpow_natCast,
    show (1 / 2 : ℝ) * (16 : ℕ) = (8 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
    cavity_power hd q, cavity_power hd₂ q]

private theorem continuous_cavity {d : ℝ} (q : ℕ) :
    Continuous (fun _ : ℝ ↦ RowPair.cavity q d) := by
  exact continuous_const

private def contourRowCheck (d : ℝ) (q : ℕ) : Prop :=
  let a := ((q : ℝ) ^ 2)⁻¹ * CheckerboardGauge.charge d ^ 4 * cavityPower q (d ^ 2) * (2099 / 2000) ^ 8
  let b := (q : ℝ) * (d ^ 8)⁻¹ * cavityPower q d * cavityPower q (d ^ 2)
  a < 1 ∧ a * (b / (46 / 125) ^ 16) < 1

set_option maxHeartbeats 6000000 in
private theorem contour_rows_checked (d : ℕ) (hd : 6 ≤ d) (hu : d ≤ 15) :
    contourRowCheck d (checkerboardContourRows d) := by
  interval_cases d <;>
    norm_num [contourRowCheck, checkerboardContourRows, CheckerboardGauge.charge,
      CheckerboardGauge.single, CheckerboardGauge.pair, cavityPower, RowPair.price, inverseFourth]

private theorem prices_mono {d e s : ℝ} (he : 5 < e) (hd : e ≤ d) (hs : 0 ≤ s)
    (q : ℕ) (hq : 2 ≤ q) :
    (0 < denseBathPackedArea .gauged d (Real.sqrt 2) s q ∧
      denseBathPackedArea .gauged d (Real.sqrt 2) s q ≤ denseBathPackedArea .gauged e (Real.sqrt 2) s q) ∧
    (0 ≤ denseBathPackedEdge .gauged d s (1 / 8) q ∧
      denseBathPackedEdge .gauged d s (1 / 8) q ≤ denseBathPackedEdge .gauged e s (1 / 8) q) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he₀ : 0 < e := by linarith
  have he₂ : 5 < e ^ 2 := by nlinarith
  have hd₀ : 0 < d := by linarith
  have hd₂ := pow_le_pow_left₀ he₀.le hd 2
  obtain ⟨hK, hK'⟩ := spin_bounds he₀ hd
  have hC := zero_lt_one.trans_le (RowPair.cavity_ge_one (show 5 < d by linarith) q)
  have hC₂ := zero_lt_one.trans_le (RowPair.cavity_ge_one (show 5 < d ^ 2 by linarith) q)
  have hC' := RowPair.cavity_antitone (by omega : 0 < q) he hd
  have hC₂' := RowPair.cavity_antitone (by omega : 0 < q) he₂ hd₂
  have hP := Real.rpow_le_rpow_of_nonpos he₀ hd (show -s / 2 ≤ 0 by linarith)
  have hR := hK.trans_le hK'
  have hB := hC.trans_le hC'
  have hB₂ := hC₂.trans_le hC₂'
  simp only [denseBathPackedArea, denseBathPackedEdge, DenseBathSpinRule.bulk, DenseBathSpinRule.edge, DenseBathSpinRule.cavity,
    Real.one_rpow, mul_one]
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · gcongr
  · gcongr

private def contourBase (d : ℝ) (q : ℕ) (s : ℝ) :=
  denseBathPackedArea .gauged d (Real.sqrt 2) s q * (2099 / 2000) *
    max 1 (denseBathPackedEdge .gauged d s (1 / 8) q / (46 / 125)) ^ 2

private theorem contour_checked_at_one {d : ℝ} {q : ℕ} (hd : 5 < d) (hq : 2 ≤ q)
    (h : contourRowCheck d q) : contourBase d q 1 < 1 := by
  let t := denseBathPackedEdge .gauged d 1 (1 / 8) q / (46 / 125)
  apply lt_of_pow_lt_pow_left₀ 8 zero_le_one
  rw [contourBase, one_pow, mul_pow, mul_pow, area_power hd q hq, ← pow_mul]
  rcases le_total t 1 with ht | ht
  · rw [max_eq_left ht, one_pow, mul_one]
    exact h.1
  rw [max_eq_right ht, show 2 * 8 = 16 by rfl]
  unfold t
  rw [div_pow _ _ 16, edge_power hd q hq]
  exact h.2

private theorem contour_at_one {D : ℕ} (hD : 5 < D) :
    contourBase D (checkerboardContourRows D) 1 < 1 := by
  have hq := checkerboardContourRows_ge_two D
  have hd : 6 ≤ min D 15 := by omega
  have he : (5 : ℝ) < min D 15 := by exact_mod_cast hd
  have hEq : checkerboardContourRows (min D 15) = checkerboardContourRows D := by
    rcases le_total D 15 with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    change 2 = checkerboardContourRows D
    unfold checkerboardContourRows
    split <;> omega
  have h := contour_rows_checked (min D 15) hd (min_le_right _ _)
  rw [hEq] at h
  have hde : ((min D 15 : ℕ) : ℝ) ≤ D := by exact_mod_cast min_le_left D 15
  obtain ⟨⟨hx, hx'⟩, ⟨ht, ht'⟩⟩ := prices_mono he hde zero_le_one _ hq
  refine lt_of_le_of_lt ?_ (contour_checked_at_one he hq h)
  have hx₀ := hx.trans_le hx'
  unfold contourBase
  gcongr

private theorem continuous_base {d : ℝ} (hd : 5 < d) (q : ℕ) (hq : 2 ≤ q) :
    Continuous (contourBase d q) := by
  have hd₀ : 0 < d := by linarith
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq' := Real.continuous_const_rpow hq₀.ne'
  have hD := Real.continuous_const_rpow hd₀.ne'
  have hK := Real.continuous_const_rpow (one_ne_zero : (1 : ℝ) ≠ 0)
  have hK₂ := Real.continuous_const_rpow
    (spin_bounds hd₀ le_rfl).1.ne'
  have hC := continuous_cavity (d := d) q
  have hC₂ := continuous_cavity (d := d ^ 2) q
  have hx : Continuous (fun s ↦ denseBathPackedArea .gauged d (Real.sqrt 2) s q) :=
    ((hq'.comp (continuous_id.neg.div_const _)).mul (hK₂.comp (continuous_id.div_const 2))).mul hC₂
  have hroot := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have ht : Continuous (fun s ↦ denseBathPackedEdge .gauged d s (1 / 8) q) :=
    ((((hq'.comp ((continuous_id.mul_const _).div_const 2)).mul
      (hD.comp (continuous_id.neg.div_const 2))).mul (hK.comp (continuous_id.div_const 4))).mul
        (hroot.comp hC)).mul (hroot.comp hC₂)
  exact (hx.mul continuous_const).mul ((continuous_const.max (ht.div_const _)).pow 2)

/-- Move left of s = 1 only after verifying the strict contour
inequality. Both constants are chosen before the side length and
all histories. The seam inflation stays in the torus tail. -/
theorem checkerboard_denseRate {D : ℕ} (hD : 5 < D) :
    ∃ s ρ : ℝ, DenseBathRate .gauged D (Real.sqrt 2) (1 / 8) s ρ (checkerboardContourRows D) := by
  let q := checkerboardContourRows D
  have hd : (5 : ℝ) < D := by exact_mod_cast hD
  have hq : 2 ≤ q := checkerboardContourRows_ge_two D
  obtain ⟨ρ, hρ, hρ₁⟩ := exists_between (max_lt zero_lt_one (contour_at_one hD))
  have h : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 ∧ contourBase D q s < ρ := by
    filter_upwards [eventually_mem_nhdsWithin, (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      ((continuous_base hd q hq).continuousAt.eventually
        (gt_mem_nhds (lt_of_le_of_lt (le_max_right _ _) hρ))).filter_mono nhdsWithin_le_nhds]
      with s hs hp he using ⟨hp, hs, he⟩
  obtain ⟨s, hs, hs₁, hb⟩ := h.exists
  obtain ⟨⟨hx, _⟩, ⟨ht, _⟩⟩ := prices_mono hd le_rfl hs.le q hq
  refine ⟨s, ρ, hs, hs₁, lt_of_le_of_lt (le_max_left _ _) hρ, hρ₁, hx, ht, ?_⟩
  refine weighted_rootedTorusSupportTail_of_summable hx ht (by norm_num) (by norm_num)
    checkerboard_polygon_series.1 (denseBath_packedInflation_ge_one .gauged hq
      (by exact_mod_cast (show DenseBathSpinRule.gauged.order < D from hD)) hs.le)
    hρ₁ (lt_of_le_of_lt ?_ hb)
  unfold contourBase
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith only [checkerboard_polygon_series.2]) hx.le

end PEPSProofs.ReadoutBorn
