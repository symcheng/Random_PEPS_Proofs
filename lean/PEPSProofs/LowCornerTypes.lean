import PEPSProofs.UniformFrontierCertificate

/-! Dimensions and rational coefficients of normalized deletion for the
three low-dimensional full-torus pairs. The order here is bond, physical. -/

namespace PEPSProofs.LowCorner

def Pair (D p : ℕ) : Prop :=
  (D = 3 ∧ p = 2) ∨ (D = 4 ∧ p = 2) ∨ (D = 2 ∧ p = 3)

theorem Pair.bounds {D p : ℕ} (h : Pair D p) :
    2 ≤ D ∧ D ≤ 4 ∧ 2 ≤ p ∧ 6 ≤ p * D := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

def rate : ℚ := 49 / 50

def alpha (D : ℕ) (selected : Bool) : ℚ :=
  if selected then
    if D = 2 then 209 / 243 else if D = 3 then 43 / 54 else 313 / 440
  else if D = 4 then 2 / 3 else 5 / 7

def mass (D p n j : ℕ) : ℚ :=
  let i := 4 - n
  let k := (p : ℚ) * D ^ n
  (1 / (D : ℚ)) ^ (i - j) *
    (1 + (FrontierFive.inverseSecond k - 1) * alpha D false ^ (i - j) * alpha D true ^ j)

end PEPSProofs.LowCorner
