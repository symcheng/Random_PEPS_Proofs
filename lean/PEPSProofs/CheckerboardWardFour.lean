import PEPSProofs.CheckerboardWardCycleSearch

/-! Four-copy Gram systems for fd:eq:checker6purity. Integer numerators
can be supplied externally. The kernel checks the entire system before
it is used to identify a Haar average. -/

open Matrix PermutationRepresentation TensorPower
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {k : ℕ}

def cbWardNumerator (u : Equiv.Perm (Fin k) → ℤ) (d : ℕ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  (u σ : ℂ) / (6 * d)

theorem cbWard_integer_gram (τ ρ : Equiv.Perm (Fin k)) (b : ℤ)
    (u : Equiv.Perm (Fin k) → ℤ) (d : ℕ) (hd : 0 < d)
    (h : ∀ π, (∑ σ, u σ * 12 ^ cbWardCount (π⁻¹ * σ)) =
      (d : ℤ) * ((6 * 6 ^ cbWardCount (π⁻¹ * τ) - b * 6 ^ cbWardCount (π⁻¹ * ρ)) *
        2 ^ cbWardCount π)) :
    cbWardWhiteGram τ ρ (b / 6) (cbWardNumerator u d) := by
  intro π
  simp only [cbWard_cycles_count, cbWardNumerator, div_mul_eq_mul_div, ← Finset.sum_div]
  have he := congrArg (fun n : ℤ ↦ (n : ℂ)) (h π)
  push_cast at he
  rw [he]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem cbWard_numerator_sum (u : Equiv.Perm (Fin k) → ℤ) (d : ℕ)
    (keep : Equiv.Perm (Fin k) → Bool) :
    (∑ σ, if keep σ then ‖cbWardNumerator u d σ‖ else 0) =
    ((∑ σ, if keep σ then (u σ).natAbs else 0 : ℕ) : ℝ) / (6 * d) := by
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  cases he : keep σ <;> simp [cbWardNumerator, Complex.norm_intCast]

abbrev cbWardDensity4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
abbrev cbWardAll4 : Equiv.Perm (Fin 4) := cbWardDensity4 * Equiv.swap 2 3

/-- The first three images determine the fourth. The coefficients
have the common denominator 6 * 1716 in both systems. -/
def cbWardTable4 (signal : Bool) (σ : Equiv.Perm (Fin 4)) : ℤ :=
  match (σ 0).val, (σ 1).val, (σ 2).val with
  | 0, 1, 2 => if signal then -52 else 164
  | 0, 1, 3
  | 1, 0, 2 => if signal && σ 2 == 2 then -206 else 634
  | 0, 2, 1
  | 0, 3, 2
  | 1, 2, 3
  | 1, 3, 0
  | 2, 0, 3
  | 2, 1, 0
  | 3, 0, 1
  | 3, 1, 2 => -5
  | 0, 2, 3
  | 0, 3, 1
  | 1, 2, 0
  | 1, 3, 2
  | 2, 0, 1
  | 2, 1, 3
  | 3, 0, 2
  | 3, 1, 0 => 2
  | 1, 0, 3 => 2468
  | 2, 3, 0
  | 3, 2, 1 => 56
  | 2, 3, 1
  | 3, 2, 0 => -14
  | _, _, _ => 0

def cbWardKeep4 (signal : Bool) (σ : Equiv.Perm (Fin 4)) :=
  !signal || (σ 2 != 2 && σ 3 != 3)

theorem cbWard_table4_sums :
    (∑ σ, if cbWardKeep4 false σ then (cbWardTable4 false σ).natAbs else 0) = 4096 ∧
    (∑ σ, if cbWardKeep4 true σ then (cbWardTable4 true σ).natAbs else 0) = 3270 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem cbWard_table4_equations (signal : Bool) (π : Equiv.Perm (Fin 4)) :
    (∑ σ, cbWardTable4 signal σ * 12 ^ cbWardCount (π⁻¹ * σ)) =
      (1716 : ℤ) * ((6 * 6 ^ cbWardCount (π⁻¹ * cbWardAll4) -
        (if signal then 1 else 0) * 6 ^ cbWardCount (π⁻¹ * cbWardDensity4)) * 2 ^ cbWardCount π) := by
  revert signal π
  decide +kernel

theorem cbWard_four_twirl (signal : Bool) :
    unitaryTwirl (cbWardWhiteProbe cbWardAll4 cbWardDensity4 (if signal then 1 / 6 else 0)) =
      ∑ σ, cbWardNumerator (cbWardTable4 signal) 1716 σ • permOp (copyPerm CbWardWhite 4) σ := by
  apply (cbWard_white_twirl (by decide) _ _ _ _).mp
  have he := cbWard_integer_gram cbWardAll4 cbWardDensity4 (if signal then 1 else 0)
    (cbWardTable4 signal) 1716 (by decide) (cbWard_table4_equations signal)
  cases signal <;> simpa using he

theorem cbWard_four_prices :
    (∑ σ, ‖cbWardNumerator (cbWardTable4 false) 1716 σ‖) = 512 / 1287 ∧
      (∑ σ, if cbWardKeep4 true σ then ‖cbWardNumerator (cbWardTable4 true) 1716 σ‖ else 0) /
        (70 / 143) = 109 / 168 := by
  have hu := cbWard_numerator_sum (cbWardTable4 false) 1716 (cbWardKeep4 false)
  have hs := cbWard_numerator_sum (cbWardTable4 true) 1716 (cbWardKeep4 true)
  rw [cbWard_table4_sums.1] at hu
  rw [cbWard_table4_sums.2] at hs
  simp only [cbWardKeep4, Bool.not_false, Bool.true_or, ↓reduceIte] at hu
  rw [hu, hs]
  norm_num

end PEPSProofs.ReadoutBorn
