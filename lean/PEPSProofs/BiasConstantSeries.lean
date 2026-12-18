import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite truncations of the hypergeometric factor in
`bias:lem:meaninverse` at q = 3/2. -/

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Coefficients of S at q = 3/2, starting with the constant term. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => coeff n * ((n : ℝ) + 1 / 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    positivity

namespace Series

/-- Include all terms of degree at most n. -/
def poly (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), coeff i * x ^ i

def value (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) * Real.exp (-x) * poly n x

/-- The contribution of the paired coefficients in the derivative. -/
def loss (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (3 / 4) * coeff i / ((i + 1 : ℝ) * (i + 2 : ℝ)) * x ^ (i + 1)

def slope (n : ℕ) (x : ℝ) : ℝ := 3 / 2 - loss n x - coeff n * x ^ (n + 1)

theorem slope_succ (n : ℕ) (x : ℝ) :
    slope (n + 1) x = slope n x +
      coeff (n + 1) * x ^ (n + 1) * (3 / 2 + (n + 1 : ℝ) - x) := by
  have h : loss (n + 1) x = loss n x +
      (3 / 4) * coeff n / ((n + 1 : ℝ) * (n + 2 : ℝ)) * x ^ (n + 1) :=
    Finset.sum_range_succ _ _
  rw [slope, h, slope, coeff, pow_succ x (n + 1)]
  field_simp
  ring

end Series

end PEPSProofs.BiasConstant
