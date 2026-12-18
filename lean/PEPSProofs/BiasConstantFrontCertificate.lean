import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases

/-! Local arithmetic for the frontier count in the proof of `bias:thm:constant`. -/

noncomputable section

namespace PEPSProofs.BiasConstant.Front

def f : ℝ := 2.1191
def t : ℝ := 0.93783
def r : ℝ := 0.70664
def s : ℝ := 0.82742
def u : ℝ := 0.92578
def a : ℝ := 0.20012
def c : ℝ := 1.5511

def forced (h l : ℕ) : ℕ := max (l - 1) (l * (h - 1))
def contacts (h l d : ℕ) : ℕ := max (forced h l) d
def reach (_h l : ℕ) : ℕ := 2 * (l - 1)

set_option maxHeartbeats 1500000 in
/-- After solving for `k`, the four degree constraints give 35 cases. -/
theorem local_certificate (h j k l d : ℕ) (hh : 1 ≤ h) (hsum : h + j + k + l = 4) (hd : d ≤ l) :
    s ^ j + a * c ^ (h - 1) * t ^ j * f ^ l * r ^ d *
      s ^ (contacts h l d - d) * u ^ (reach h l - contacts h l d) ≤
      f * t ^ (h - 1) * r ^ j * s ^ k * u ^ d := by
  have hh' : h ≤ 4 := by omega
  have hl : l ≤ 4 - h := by omega
  have hj : j ≤ 4 - h - l := by omega
  have hk : k = 4 - h - l - j := by omega
  rw [hk]
  interval_cases h <;> interval_cases l <;> interval_cases j <;> interval_cases d <;>
    norm_num [contacts, forced, reach, f, t, r, s, u, a, c]

end PEPSProofs.BiasConstant.Front
