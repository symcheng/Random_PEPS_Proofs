import PEPSProofs.CheckerboardSevenBondGauges

/-! Rational caps sufficient for each spin column of checkerboard_seven_check.
The 10 extra numerator units give exactly its allowed 10^(-6) slack.
These are upper targets, not assertions about the maxima over the spin rows. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

def spinDual : Bool → ℕ → ℤ
  | false, 1 => 4190
  | false, 2 => 35424
  | false, 3 => 104600
  | false, 4 => 262992
  | true, 1 => -3475935
  | true, 2 => -3443849
  | true, 3 => -3403898
  | true, 4 => -3261197
  | _, _ => 0

def spinCharge (c : Bool) (d i : ℕ) : ℚ :=
  ((spinDual c d : ℚ) + (if i = 1 then 437358 else 0) + 10) / 10000000

def spinCap : Bool → ℕ → ℕ → ℕ
  | false, 1, 1 => 11931814
  | false, 2, 1 => 12081820
  | false, 2, 2 => 10142745
  | false, 3, 1 => 12420797
  | false, 3, 2 => 10427317
  | false, 4, 1 => 13233203
  | false, 4, 2 => 11109336
  | true, 1, 1 => 2965834
  | true, 2, 1 => 3004144
  | true, 2, 2 => 2521993
  | true, 3, 1 => 3052537
  | true, 3, 2 => 2562619
  | true, 4, 1 => 3231846
  | true, 4, 2 => 2713149
  | _, _, _ => 0

/-- Use the absolute exponential remainder on one eighth of the exponent.
This also covers the negative white charges. -/
def expMinorant (t : ℚ) : ℚ :=
  (∑ m ∈ Finset.range 8, t ^ m / m.factorial) - |t| ^ 8 * (9 / (40320 * 8))

theorem expMinorant_le {t : ℚ} (ht : |t| ≤ 1) :
    (expMinorant t : ℝ) ≤ Real.exp (t : ℝ) := by
  have ht' : |(t : ℝ)| ≤ 1 := by exact_mod_cast ht
  have h := sub_le_comm.mp (abs_sub_le_iff.mp (Real.exp_bound ht' (n := 8) (by decide))).2
  unfold expMinorant
  push_cast
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero] at h ⊢
  exact h

theorem capTargets :
    ∀ z ∈ spinColumns,
      let t := spinCharge z.1 z.2.1 z.2.2 / 2
      |t| ≤ 1 ∧ 0 ≤ expMinorant t ∧
        (spinCap z.1 z.2.1 z.2.2 : ℚ) / 10000000 ≤ expMinorant t ^ 8 := by
  decide +kernel

theorem spinCap_le_exp {c : Bool} {d i : ℕ} (hz : (c, d, i) ∈ spinColumns) :
    (spinCap c d i : ℝ) / 10000000 ≤ Real.exp (4 * (spinCharge c d i : ℝ)) := by
  obtain ⟨ht, hp, hc⟩ := capTargets (c, d, i) hz
  have he := (Rat.cast_le (K := ℝ)).mpr hc
  rw [Rat.cast_pow] at he
  have H := he.trans (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hp) (expMinorant_le ht) 8)
  rw [← Real.exp_nat_mul] at H
  push_cast at H
  refine H.trans_eq ?_
  congr 1
  ring

theorem spin_log_bound {c : Bool} {d i : ℕ} (hz : (c, d, i) ∈ spinColumns)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ (spinCap c d i : ℝ) / 10000000) :
    Real.log x / 4 ≤ (spinCharge c d i : ℝ) := by
  have he := (Real.log_le_iff_le_exp hx).mpr (hu.trans (spinCap_le_exp hz))
  linarith only [he]

/-- The numerical obligation still to be discharged, with no free table inputs. -/
def SpinChecks : Prop :=
  ∀ c d i, (c, d, i) ∈ spinColumns →
    ∀ a, rowCheck sevenGauge c d i (spinCap c d i) a

theorem spinChecks_count :
    (spinColumns ×ˢ (Finset.univ : Finset WickEightSixOrbitIndex)).card = 2072 := by
  rw [Finset.card_product, spinColumns_card, Finset.card_univ, Fintype.card_fin]
  rfl

theorem siteRow_of_spinChecks (H : SpinChecks) {c : Bool} {d : ℕ}
    {V : Type*} [LinearOrder V] (h : V → Option (Fin 2))
    {r v : V} (hv : v ≠ r) (hc : c = true → h v = none)
    (P : Finset V) (σ : V → WickEightSpin) (hP : (c, d, P.card) ∈ spinColumns)
    (hσ : ∀ w ∈ P, σ w ∈ wickEightSpinStates) :
    (∑ y ∈ wickEightSpinStates, sitePrice h r v y * kernel 7 y 1 ^ (4 - d) *
      (gauge sevenGauge c y : ℝ) ^ (d - P.card) * ∏ w ∈ P, kernel 7 (σ w) y) ≤
      ((7 : ℝ)⁻¹) ^ (2 * (4 - d)) *
      (Real.exp (4 * (spinCharge c d P.card : ℝ)) * ∏ w ∈ P, (gauge sevenGauge (!c) (σ w) : ℝ)) := by
  refine (siteRow_le sevenGauge c d h hv hc P σ sevenGauge_pos hP (H c d _ hP) hσ).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (spinCap_le_exp hP)
    (Finset.prod_nonneg fun w hw ↦ (sevenGauge_spin_pos (!c) (hσ w hw)).le)) (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
