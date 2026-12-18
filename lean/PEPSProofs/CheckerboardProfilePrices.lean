import PEPSProofs.CheckerboardWeightedSpin
import PEPSProofs.DenseBathRowStep
import PEPSProofs.DenseBathMixedCost

/-! The deletion prices are single (A), extra (F), base (C), margin (H)
and premium (R). Only measured vertices pay R, including in multi-leg steps. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

def rows : ℕ → ℕ
  | 6 => 70
  | 7 => 23
  | 8 => 12
  | 9 => 7
  | 10 => 5
  | 11 => 4
  | 12 => 3
  | _ => 2

private def prices : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 6 => (1087994, 3421808, 1018031, 1007201, 1186375)
  | 7 => (1120200, 2708700, 1019700, 1031200, 1128200)
  | 8 => (1161100, 2285200, 1021700, 1031200, 1091700)
  | 9 => (1222300, 1989200, 1025100, 1034900, 1066400)
  | 10 => (1272936, 1776001, 1026410, 1026683, 1049251)
  | 11 => (1261163, 1683756, 1064820, 1000389, 1000000)
  | 12 => (1344457, 1519907, 1056562, 1002226, 1000000)
  | 13 => (1535257, 1321727, 1052097, 1006357, 1000000)
  | 14 => (1489856, 1287888, 1044701, 1000000, 1000000)
  | _ => (1000000, 1000000, 1000000, 1000000, 1000000)

def single (D : ℕ) := ((prices D).1 : ℝ) / 1000000
def extra (D : ℕ) := ((prices D).2.1 : ℝ) / 1000000
def base (D : ℕ) := ((prices D).2.2.1 : ℝ) / 1000000
def margin (D : ℕ) := ((prices D).2.2.2.1 : ℝ) / 1000000
def premium (D : ℕ) := ((prices D).2.2.2.2 : ℝ) / 1000000

def scheme (D : ℕ) : CheckerboardWeighted := if 13 ≤ D then .thirteen else .seven

def bulk (D : ℕ) :=
  if 13 ≤ D then (501 / 500 : ℝ) else if 7 ≤ D then 136 / 125 else CheckerboardGauge.charge D

def ratio (D : ℕ) :=
  if 13 ≤ D then (2561 / 2505 : ℝ) else if 7 ≤ D then 1 else
    CheckerboardGauge.single (D : ℝ)⁻¹ / CheckerboardGauge.charge D

def seam (D : ℕ) := if 7 ≤ D then 16 * ratio D else (4 : ℝ)

variable {D : ℕ}

/-- At dimension six the single-predecessor saving pays for two
powers of the ratio at the fixed root. -/
theorem gauge_discount (hd : 6 ≤ D) (h : ¬7 ≤ D) :
    CheckerboardGauge.Discount D (ratio D) := by
  have hD : D = 6 := by omega
  subst D
  constructor <;> norm_num [ratio, CheckerboardGauge.charge, CheckerboardGauge.single,
    CheckerboardGauge.pair]

def areaCap : ℕ → ℝ
  | 6 => 111 / 250
  | 7 => 15 / 29
  | 8 => 3 / 5
  | 9 => 36 / 53
  | 10 => 14 / 19
  | 11 => 4 / 5
  | 12 => 21 / 25
  | 13 => 31 / 35
  | _ => 8 / 9

def perimeterCap : ℕ → ℝ
  | 6 => 56727 / 100000
  | 7 => 13 / 25
  | 8 => 19 / 40
  | 9 => 33 / 74
  | 10 => 8 / 19
  | 11 => 2 / 5
  | 12 => 5 / 13
  | 13 => 13 / 34
  | _ => 4 / 11

theorem caps_pos (D : ℕ) : 0 < areaCap D ∧ 0 < perimeterCap D := by
  constructor
  · unfold areaCap
    split <;> norm_num
  unfold perimeterCap
  split <;> norm_num

/-- The powers count copies of the site and polygon estimates, respectively. -/
theorem caps_mix (hd : 6 ≤ D) (hu : D ≤ 14) :
    ∃ i j : ℕ, 0 < i + j ∧ areaCap D ^ (i + j) ≤ (344 / 1000) ^ i * (955 / 1000) ^ j ∧
      perimeterCap D ^ (i + j) ≤ (6555 / 10000) ^ i * (46 / 125) ^ j := by
  interval_cases D
  · exact ⟨3, 1, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨3, 2, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨4, 5, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨1, 2, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨1, 3, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨1, 5, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨1, 7, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨1, 13, by norm_num [areaCap, perimeterCap]⟩
  · exact ⟨0, 1, by norm_num [areaCap, perimeterCap]⟩

/-- Use the same two strict caps for the nine interpolation checks.
Here x and t are already raised to powers four and sixteen. -/
def Test (D : ℕ) : Prop :=
  let u : ℝ := 1 / rows D * premium D ^ 6
  let x := u * bulk D ^ 2 * base D ^ 4 * (premium D)⁻¹ ^ 4
  let t := u⁻¹ * ((D : ℝ) ^ 8)⁻¹ * ratio D ^ 4 * (single D * premium D) ^ 8 * base D ^ 16 * margin D ^ 16
  (1 ≤ single D ∧ 1 ≤ extra D ∧ 1 ≤ base D) ∧
  RowPair.price (rows D) D ≤ (single D * extra D * base D * premium D) ^ 2 ∧
  RowPair.price (rows D) ((D : ℝ) ^ 2) ≤ (base D * premium D) ^ 2 ∧
  (1 / (D : ℝ) + 1) * MixedProbe.inverseSix (rows D * (D : ℝ)) ≤ (single D * base D) ^ 2 ∧
  u < 1 ∧
  x < areaCap D ^ 4 ∧ t < perimeterCap D ^ 16 ∧
  1 ≤ margin D ∧ extra D ^ 8 * u ^ 3 < margin D ^ 24 ∧
  1 ≤ premium D ∧
  (1 / (D : ℝ) ^ 2 + 1) * MixedProbe.inverseSix (rows D * (D : ℝ) ^ 2) ≤ base D ^ 2

theorem rows_ge_two (D : ℕ) : 2 ≤ rows D := by
  unfold rows
  split <;> decide

/-- The exact coefficients and physical row budget of the two gauges. -/
theorem weighted_prices (hd : 7 ≤ D) :
    (scheme D).dim ≤ D ∧ (scheme D).minRows ≤ rows D ∧ bulk D = (scheme D).bulk ∧
      ratio D = (scheme D).ratio ∧ seam D = (scheme D).seam := by
  by_cases h : 13 ≤ D
  · simp only [scheme, bulk, ratio, seam, ite_eq_left hd, ite_eq_left h, CheckerboardWeighted.seam]
    refine ⟨h, rows_ge_two D, ?_, ?_, ?_⟩
    · change (501 / 500 : ℝ) = ((2505 : ℕ) : ℝ) / 2500
      norm_num
    · rfl
    rfl
  simp only [scheme, bulk, ratio, seam, ite_eq_right h, ite_eq_left hd, CheckerboardWeighted.seam]
  have hq : 3 ≤ rows D := by interval_cases D <;> decide
  have hr : CheckerboardWeighted.seven.ratio = 1 := by
    change ((2720 : ℕ) : ℝ) / ((2720 : ℕ) : ℝ) = 1
    norm_num
  refine ⟨hd, hq, ?_, hr.symm, congrArg (16 * ·) hr.symm⟩
  change (136 / 125 : ℝ) = ((2720 : ℕ) : ℝ) / 2500
  norm_num

set_option maxHeartbeats 6000000 in
theorem checked (hd : 6 ≤ D) (hu : D ≤ 14) : Test D := by
  interval_cases D <;>
    norm_num [Test, rows, single, extra, base, margin, premium, prices, bulk, ratio, areaCap, perimeterCap,
      CheckerboardGauge.charge,
      CheckerboardGauge.single, CheckerboardGauge.pair, RowPair.price, inverseFourth,
      MixedProbe.inverseSix, Finset.prod_range_succ]

theorem costs (hd : 6 ≤ D) (hu : D ≤ 14) :
    1 ≤ single D ∧ 1 ≤ extra D ∧ 1 ≤ base D := by
  exact (checked hd hu).1

theorem shape (hd : 6 ≤ D) : 6 < rows D * D := by
  exact lt_of_lt_of_le (by decide : 6 < 2 * 6) (Nat.mul_le_mul (rows_ge_two D) hd)

theorem premium_ge_one (hd : 6 ≤ D) (hu : D ≤ 14) : 1 ≤ premium D :=
  (checked hd hu).2.2.2.2.2.2.2.2.2.1

theorem selected_price (hd : 6 ≤ D) (hu : D ≤ 14) :
    RowPair.cavity (rows D) D ≤ single D * extra D * base D * premium D := by
  obtain ⟨ha, hf, hc⟩ := costs hd hu
  rw [RowPair.cavity, Real.sqrt_le_iff]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hf))
    (zero_le_one.trans hc)) (zero_le_one.trans (premium_ge_one hd hu)), (checked hd hu).2.1⟩

theorem multi_price (hd : 6 ≤ D) (hu : D ≤ 14) {d : ℝ} (h : (D : ℝ) ^ 2 ≤ d) :
    RowPair.cavity (rows D) d ≤ base D * premium D := by
  have hD : (6 : ℝ) ≤ D := by exact_mod_cast hd
  refine (RowPair.cavity_antitone (show 0 < rows D from lt_of_lt_of_le (by decide) (rows_ge_two D)) (by nlinarith) h).trans ?_
  rw [RowPair.cavity, Real.sqrt_le_iff]
  exact ⟨mul_nonneg (zero_le_one.trans (costs hd hu).2.2)
    (zero_le_one.trans (premium_ge_one hd hu)), (checked hd hu).2.2.1⟩

theorem margin_ge_one (hd : 6 ≤ D) (hu : D ≤ 14) : 1 ≤ margin D := by
  exact (checked hd hu).2.2.2.2.2.2.2.1

end PEPSProofs.ReadoutBorn.CheckerboardProfile
