import PEPSProofs.CheckerboardNineActivity
import PEPSProofs.CheckerboardLeafCount

/-! The square-root activity in the independent-set window estimate.
Use the actual boundary of S for the packing inequality. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def packed (L n b : ℕ) : ℝ :=
  47 ^ (1 / 2 : ℝ) * 16 ^ ((n : ℝ) / L) * price 2 ^ ((n : ℝ) / 2) *
    (9 : ℝ)⁻¹ ^ ((b : ℝ) / 2) * ratio ^ ((b : ℝ) / 4) *
    physical 2 ^ ((n : ℝ) / 2 - (b : ℝ) / 8)

theorem positive : 0 < price 2 ∧ 0 < ratio ∧ 0 < physical 2 ∧ physical 2 ≤ 1 := by
  norm_num [price, ratio, physical, rankNumerator, rowNumerator]

theorem packed_pos (L n b : ℕ) : 0 < packed L n b := by
  obtain ⟨hp, hr, ha, _⟩ := positive
  unfold packed
  positivity

theorem pack {D L n b m : ℕ} (hD : 9 ≤ D) (hcount : 4 * n ≤ 8 * m + b) :
    (47 * ((D : ℝ)⁻¹ ^ b * (ratio ^ ((b : ℝ) / 2) * 16 ^ (2 * (n : ℝ) / L)) *
      (price 2 ^ n * (physical 2 ^ 2) ^ m))) ^ (1 / 2 : ℝ) ≤ packed L n b := by
  obtain ⟨hp, hr, ha, ha'⟩ := positive
  have hd : 0 < D := by omega
  have hm : 4 * (n : ℝ) ≤ 8 * m + b := by exact_mod_cast hcount
  have h := mul_le_mul_of_nonpos_right hm (Real.log_nonpos ha.le ha')
  have hg := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (by exact_mod_cast hD : 9 ≤ (D : ℝ))) (Nat.cast_nonneg b)
  apply (Real.log_le_log_iff (by positivity) (packed_pos L n b)).mp
  unfold packed
  repeat' first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_pow]
    | rw [Real.log_inv]
  push_cast
  simp only [div_eq_mul_inv]
  linarith only [h, hg]

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem packed_activity (hD : 9 ≤ D) (H K : Finset TV) (y : H → Fin 2)
    (hHK : H ⊆ K) (hK : ∀ x ∈ K, ∀ z ∈ K, ¬(Γ).Adj x z)
    (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2) :
    (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂gaussianGraphLaw Γ D 2) ^
        (1 / 2 : ℝ) ≤ ENNReal.ofReal (packed L S.card (supportBoundaryCount Γ S)) := by
  obtain ⟨hp, hr, _, _⟩ := positive
  have hc : 4 * S.card ≤ 8 * (S \ K).card + supportBoundaryCount Γ S :=
    (Nat.le_add_right _ _).trans (checkerboard_leafCount hK S).2.2
  refine (ENNReal.rpow_le_rpow (activity hD H K y hHK B S v hv hvK hS a)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pack hD hc)

end PEPSProofs.ReadoutBorn.CheckerboardNine
