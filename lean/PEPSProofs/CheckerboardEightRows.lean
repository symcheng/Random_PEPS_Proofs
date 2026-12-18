import PEPSProofs.ReadoutWickSpin

/-! Integer row certificate for ext:sec:checkerboardeight, sampling at D = 8.
Color 0 can be measured. The degree counts neighbors inside the true support.
The gauge and dual coefficients are the first row of checkerboard_eight_data.py. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

def scale : ℕ := 10000000

def rank (c : Fin 2) : ℕ := 1 + c.val

/-- Representatives in the original table are 0213, 0231, 1032, 2301, 1230, 2310.
The row test itself runs over all allowed permutations, without assuming orbit symmetry. -/
def numerator (c : Fin 2) (σ : WickSpin) : ℕ :=
  if wickSpinLength σ ≤ 1 then scale
  else if wickSpinLength σ = 2 then
    if (∃ j, σ j = j) then (if c = 0 then 3019560 else 3481730)
    else if σ 0 = 1 then (if c = 0 then 1250000 else 1274800)
    else (if c = 0 then 3025060 else 3489020)
  else if (σ 0).val / 2 = (σ 1).val / 2 then (if c = 0 then 1085760 else 1449300)
  else (if c = 0 then 1016440 else 1356610)

def spin (c : Fin 2) (d : ℕ) : ℤ :=
  if c = 0 then
    if d = 1 then 1380 else if d = 2 then 9760 else if d = 3 then 29994 else 78825
  else
    if d = 1 then -3270954 else if d = 2 then -3459024 else if d = 3 then -3432679 else -3406334

/-- Twice the log budget with the 10⁻⁶ rounding allowance. The second color
uses a lower bound for log 2 to make the Taylor argument positive. -/
def shift (c : Fin 2) (d i : ℕ) : ℤ :=
  2 * (spin c d + 10 + (if i = 1 then 233606 else 0)) + c.val * 6931471

def poly (x : ℕ) : ℕ :=
  24 * scale ^ 4 + 24 * x * scale ^ 3 + 12 * x ^ 2 * scale ^ 2 + 4 * x ^ 3 * scale + x ^ 4

def row (c : Fin 2) (d i : ℕ) (σ : WickSpin) : ℕ :=
  ∑ τ ∈ wickSpinStates, numerator c τ ^ (d - i) *
    (8 ^ (3 - wickSpinLength τ)) ^ (4 - d) * (8 ^ (3 - wickSpinDistance σ τ)) ^ i *
    rank c ^ (3 - wickSpinLength τ)

def denom (c : Fin 2) (d i : ℕ) : ℕ :=
  scale ^ (d - i) * (8 ^ 2) ^ (4 - d) * (8 ^ 3) ^ i * rank c ^ 3

def profiles : Finset (ℕ × ℕ) := {(1,1), (2,1), (2,2), (3,1), (3,2), (4,1), (4,2)}

def Checked : Prop :=
  ∀ c ∈ (Finset.univ : Finset (Fin 2)), ∀ p ∈ profiles, ∀ σ ∈ wickSpinStates,
    row c p.1 p.2 σ * (scale ^ p.2 * (24 * scale ^ 4 * rank c)) ≤
      numerator (1 - c) σ ^ p.2 * poly (shift c p.1 p.2).toNat * denom c p.1 p.2

theorem tests : (Finset.univ : Finset (Fin 2)).card * profiles.card * wickSpinStates.card = 294 := by
  rw [wickSpinStates_card]
  decide

theorem mem_profiles {d i : ℕ} (hd : d ≤ 4) (hi : i = 1 ∨ i = 2) (hid : i ≤ d) :
    (d, i) ∈ profiles := by
  simp [profiles]
  omega

theorem shift_nonneg (c : Fin 2) (d i : ℕ) : 0 ≤ shift c d i := by
  fin_cases c <;> norm_num [shift, spin] <;> split_ifs <;> norm_num

theorem gauge_bounds (c : Fin 2) (σ : WickSpin) :
    0 < numerator c σ ∧ numerator c σ ≤ scale ∧
      scale ≤ numerator c σ * 8 ^ (wickSpinLength σ - 1) := by
  have hl := (show wickSpinLength σ ≤ 3 by
    simpa [wickSpinDistance] using wickSpinDistance_le_three (1 : WickSpin) σ)
  unfold numerator scale
  interval_cases wickSpinLength σ <;> simp <;> split_ifs <;> norm_num

end PEPSProofs.ReadoutBorn.CheckerboardEight
