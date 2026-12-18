module

public import PEPSProofs.Cavity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radius and cost estimates used in the proof of `thm:A`. -/

@[expose] public section

namespace PEPSProofs

/-- The paper's positive integer radius. A nonpositive logarithmic threshold gives radius one. -/
noncomputable def prefixRadius (N : ℕ) (K β ε η : ℝ) : ℕ :=
  max 1 ⌈2 / β * Real.log
    (((N : ℝ) * K * (4 + 8 / (Real.exp 1 * β))) / (η * Real.log (1 + ε)))⌉₊

theorem prefixRadius_pos (N : ℕ) (K β ε η : ℝ) : 0 < prefixRadius N K β ε η :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem prefixRadius_ge_threshold (N : ℕ) (K β ε η : ℝ) :
    2 / β * Real.log
      (((N : ℝ) * K * (4 + 8 / (Real.exp 1 * β))) / (η * Real.log (1 + ε))) ≤
      (prefixRadius N K β ε η : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

theorem half_le_log_one_add {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have hpos : 0 < 1 + ε := by positivity
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hrew : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
  calc
    ε / 2 ≤ ε / (1 + ε) := by gcongr; linarith
    _ = 1 - (1 + ε)⁻¹ := hrew.symm
    _ ≤ Real.log (1 + ε) := by linarith

/-- Parameter-only constant in the logarithmic radius bound. -/
noncomputable def prefixRadiusFactor (K β : ℝ) : ℝ :=
  max 1 (2 * K * (4 + 8 / (Real.exp 1 * β)))

theorem prefixRadius_le_log_bound {N : ℕ} (hN : 0 < N) {K β ε η : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    (prefixRadius N K β ε η : ℝ) ≤
      1 + 2 / β * Real.log (prefixRadiusFactor K β * N / (ε * η)) := by
  let cβ := 4 + 8 / (Real.exp 1 * β)
  let B := prefixRadiusFactor K β
  have hNc : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcβ : 0 < cβ := by dsimp [cβ]; positivity
  have hB : 1 ≤ B := le_max_left _ _
  have hεη : 0 < ε * η := mul_pos hε hη
  have hlogε := half_le_log_one_add hε hε1
  let u := (N : ℝ) * K * cβ / (η * Real.log (1 + ε))
  let v := B * N / (ε * η)
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (mul_pos (mul_pos hNc hK) hcβ)
      (mul_pos hη (Real.log_pos (by linarith)))
  have hv1 : 1 ≤ v := by
    have hnum : (1 : ℝ) ≤ B * N := one_le_mul_of_one_le_of_one_le hB (by exact_mod_cast hN)
    have hden : ε * η ≤ 1 := (mul_le_mul_of_nonneg_right hε1 hη.le).trans (by simpa using hη1)
    dsimp [v]
    apply (le_div_iff₀ hεη).mpr
    simpa only [one_mul] using hden.trans hnum
  have huv : u ≤ v := by
    calc
      u ≤ ((N : ℝ) * K * cβ) / (η * (ε / 2)) := by
        dsimp only [u]
        gcongr
      _ = ((2 * K * cβ) * N) / (ε * η) := by field_simp
      _ ≤ v := by
        apply div_le_div_of_nonneg_right _ hεη.le
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNc.le
  let t := 2 / β * Real.log u
  let s := 2 / β * Real.log v
  have hts : t ≤ s :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hu huv) (by positivity)
  have hs : 0 ≤ s := mul_nonneg (by positivity) (Real.log_nonneg hv1)
  change ((max 1 ⌈t⌉₊ : ℕ) : ℝ) ≤ 1 + s
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · linarith
  · have hfloor : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
    have hceil := (Nat.ceil_mono hts).trans (Nat.ceil_le_floor_add_one s)
    have hcast : (⌈t⌉₊ : ℝ) ≤ (⌊s⌋₊ : ℝ) + 1 := by exact_mod_cast hceil
    linarith

/-- Local contraction is selected exactly when the radius is strictly below a quarter of
the side length. Otherwise the whole torus is contracted. -/
def useLocalPrefix (L radius : ℕ) : Bool := decide (4 * radius < L)

theorem useLocalPrefix_iff (L radius : ℕ) :
    useLocalPrefix L radius = true ↔ (radius : ℝ) < (L : ℝ) / 4 := by
  rw [useLocalPrefix, decide_eq_true_eq, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  rw [mul_comm (radius : ℝ)]
  norm_cast

/-- Any whole-torus bound with exponent linear in the side length can be charged
to a linear-in-radius exponent on the exact-fallback branch. -/
theorem prefix_fallback_power_le {L radius a b : ℕ} {d : ℝ} (hd : 1 ≤ d)
    (hfallback : useLocalPrefix L radius = false) :
    d ^ (a * L + b) ≤ d ^ ((4 * a) * radius + b) := by
  have hL : L ≤ 4 * radius := by
    simpa [useLocalPrefix, not_lt] using hfallback
  apply pow_le_pow_right₀ hd
  calc
    _ ≤ a * (4 * radius) + b := Nat.add_le_add_right (Nat.mul_le_mul_left a hL) b
    _ = _ := by ring

/-- Converts a bound with exponent linear in the chosen integer radius into
the arithmetic scaling in `thm:A`, with all constants displayed. -/
theorem prefix_radius_power_le {N : ℕ} (hN : 0 < N) {K β ε η d : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : 1 ≤ d) (a b : ℕ) :
    d ^ (a * prefixRadius N K β ε η + b) ≤
      (d ^ (a + b) * prefixRadiusFactor K β ^ (2 * a * Real.log d / β)) *
        ((N : ℝ) / (ε * η)) ^ (2 * a * Real.log d / β) := by
  let B := prefixRadiusFactor K β
  let x := (N : ℝ) / (ε * η)
  have hdp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx : 0 < x := div_pos (by exact_mod_cast hN) (mul_pos hε hη)
  have hrad := prefixRadius_le_log_bound hN hK hβ hε hε1 hη hη1
  have hrad' : (prefixRadius N K β ε η : ℝ) ≤ 1 + 2 / β * Real.log (B * x) := by
    simpa only [B, x, mul_div_assoc] using hrad
  have hcast : ((a * prefixRadius N K β ε η + b : ℕ) : ℝ) ≤
      ((a + b : ℕ) : ℝ) + Real.log (B * x) * (2 * a / β) := by
    push_cast
    calc
      _ ≤ (a : ℝ) * (1 + 2 / β * Real.log (B * x)) + b :=
        add_le_add (mul_le_mul_of_nonneg_left hrad' (Nat.cast_nonneg a)) le_rfl
      _ = _ := by ring
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le hd hcast).trans_eq ?_
  change d ^ (((a + b : ℕ) : ℝ) + Real.log (B * x) * (2 * a / β)) =
    (d ^ (a + b) * B ^ (2 * a * Real.log d / β)) * x ^ (2 * a * Real.log d / β)
  rw [Real.rpow_add hdp, Real.rpow_natCast, mul_assoc, ← Real.mul_rpow hB.le hx.le]
  congr 1
  rw [Real.rpow_def_of_pos hdp, Real.rpow_def_of_pos (mul_pos hB hx)]
  congr 1
  ring

end PEPSProofs
