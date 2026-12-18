import PEPSProofs.ReadoutDeletionCharge
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Combine the one-row and two-row denominator products at the fourth
root, yielding exactly the manuscript's closed-leg charge. -/

open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem deletionCharge_ofReal_one_le {d : ℝ} (hd : 4 < d) :
    1 ≤ ENNReal.ofReal (inverseFourth d) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inverseFourth_one_le hd)

theorem ofReal_cavityCharge {d : ℝ} (hd : 4 < d) :
    ENNReal.ofReal (cavityCharge d) =
      (ENNReal.ofReal (inverseFourth d) * ENNReal.ofReal (inverseFourth (2 * d))) ^ (1 / 4 : ℝ) := by
  have hd1 : 0 ≤ inverseFourth d := zero_le_one.trans (inverseFourth_one_le hd)
  have hd2 : 0 ≤ inverseFourth (2 * d) := zero_le_one.trans (inverseFourth_one_le (by linarith))
  rw [cavityCharge, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd1 hd2) (by norm_num), ENNReal.ofReal_mul hd1]

omit [Fintype V] in
/-- Site and one-closed-leg counts from the two actual orders can be
bounded by common exponents. -/
theorem nativeDeletionPlan_pair_charge {U T U' T' : Finset V}
    (full : NativeDeletionPlan G D U T) (mixed : NativeDeletionPlan G D U' T')
    (h : V → Option (Fin 2)) (hD : 5 ≤ D) (N K : ℕ)
    (hFullN : full.siteCount ≤ N) (hMixN : mixed.siteCount ≤ N)
    (hFullK : full.oneLegCount ≤ K) (hMixK : mixed.oneLegCount ≤ K) :
    ((full.cost (fun _ ↦ none) * mixed.cost h) ^ (1 / 4 : ℝ)) ≤
      (ENNReal.ofReal (cavityCharge ((D : ℝ) ^ 2))) ^ N *
        (ENNReal.ofReal (cavityCharge (D : ℝ))) ^ K := by
  let a := ENNReal.ofReal (inverseFourth ((D : ℝ) ^ 2))
  let b := ENNReal.ofReal (inverseFourth (2 * (D : ℝ) ^ 2))
  let c := ENNReal.ofReal (inverseFourth (D : ℝ))
  let d := ENNReal.ofReal (inverseFourth (2 * (D : ℝ)))
  have hDr : 4 < (D : ℝ) := by exact_mod_cast (show 4 < D by omega)
  have hD2 : 4 < (D : ℝ) ^ 2 := by nlinarith
  have ha := deletionCharge_ofReal_one_le hD2
  have hb := deletionCharge_ofReal_one_le (show 4 < 2 * (D : ℝ) ^ 2 by linarith)
  have hc := deletionCharge_ofReal_one_le hDr
  have hd := deletionCharge_ofReal_one_le (show 4 < 2 * (D : ℝ) by linarith)
  have hFull := nativeDeletionPlan_charge full hD (fun _ ↦ none) 2 (Or.inr ⟨rfl, fun _ ↦ rfl⟩)
  have hMix := nativeDeletionPlan_charge mixed hD h 1 (Or.inl rfl)
  have hFull' : full.cost (fun _ ↦ none) ≤ b ^ N * d ^ K := by
    have hf : full.cost (fun _ ↦ none) ≤ b ^ full.siteCount * d ^ full.oneLegCount := by
      simpa only [b, d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hFull
    refine hf.trans ?_
    gcongr
  have hMix' : mixed.cost h ≤ a ^ N * c ^ K := by
    have hf : mixed.cost h ≤ a ^ mixed.siteCount * c ^ mixed.oneLegCount := by
      simpa only [a, c, one_mul, Nat.cast_pow] using hMix
    refine hf.trans ?_
    gcongr
  calc
    _ ≤ ((b ^ N * d ^ K) * (a ^ N * c ^ K)) ^ (1 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow
        ((mul_le_mul_of_nonneg_right hFull' zero_le).trans (mul_le_mul_of_nonneg_left hMix' zero_le))
        (by norm_num)
    _ = (((a * b) ^ N) * ((c * d) ^ K)) ^ (1 / 4 : ℝ) := by
      simp only [mul_pow]; ac_rfl
    _ = _ := by
      rw [ofReal_cavityCharge hD2, ofReal_cavityCharge hDr]
      change (((a * b) ^ N) * ((c * d) ^ K)) ^ (1 / 4 : ℝ) =
        ((a * b) ^ (1 / 4 : ℝ)) ^ N * ((c * d) ^ (1 / 4 : ℝ)) ^ K
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hPow (x : ℝ≥0∞) (m : ℕ) : (x ^ m) ^ (1 / 4 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ m := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm (m : ℝ) (1 / 4 : ℝ)]
      rw [hPow, hPow]

end PEPSProofs.ReadoutBorn
