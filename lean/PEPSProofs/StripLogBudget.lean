import PEPSProofs.StripLogPlan
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Size and error bounds for logarithmic strips on the square torus. -/

open TNLean.PEPS (TorusVertex)

namespace PEPSProofs.StripLog

/-- The integral width includes the separator. The binary logarithm gives a
polynomial bound on the transfer matrix dimension. -/
def logarithmicWidth (L : ℕ) : ℕ := min L ((L * L).log2 + 1)

theorem logarithmicWidth_pos {L : ℕ} (hL : 0 < L) : 0 < logarithmicWidth L :=
  lt_min hL (Nat.succ_pos _)

theorem logarithmicWidth_le (L : ℕ) : logarithmicWidth L ≤ L := min_le_left _ _

theorem transferSize_le (L : ℕ) (hL : 0 < L) :
    4 ^ logarithmicWidth L ≤ 4 * (L * L) ^ 2 := by
  let N := L * L
  have hN : N ≠ 0 := (Nat.mul_pos hL hL).ne'
  have hp : 2 ^ N.log2 ≤ N := (Nat.le_log2 hN).mp le_rfl
  calc
    4 ^ logarithmicWidth L ≤ 4 ^ (N.log2 + 1) := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
    _ = 4 * (2 ^ N.log2) ^ 2 := by rw [pow_succ, ← pow_mul, Nat.mul_comm N.log2, pow_mul]; ring
    _ ≤ 4 * N ^ 2 := by gcongr

theorem log_volume_le_width (L : ℕ) (hL : 0 < L) :
    Real.log ((L * L : ℕ) : ℝ) ≤ 2 * (logarithmicWidth L : ℝ) := by
  let N := L * L
  have hN : 0 < N := Nat.mul_pos hL hL
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have h1 : Real.log ((L * L : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hLr.ne' hLr.ne']
    linarith [Real.log_le_sub_one_of_pos hLr]
  have h2 : Real.log (N : ℝ) ≤ 2 * ((N.log2 + 1 : ℕ) : ℝ) := by
    have hn : N < 2 ^ (N.log2 + 1) := (Nat.log2_lt hN.ne').mp (Nat.lt_succ_self _)
    have hl := Real.log_le_log hNr (show (N : ℝ) ≤ (2 : ℝ) ^ (N.log2 + 1) by exact_mod_cast hn.le)
    rw [Real.log_pow] at hl
    have ht : Real.log (2 : ℝ) ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact hl.trans (by rw [mul_comm]; gcongr)
  have hmin : (logarithmicWidth L : ℝ) = min (L : ℝ) ((N.log2 + 1 : ℕ) : ℝ) := Nat.cast_min _ _
  rw [hmin, mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
  exact le_min h1 h2

/-- At most a constant divided by log volume of the sites are separators. -/
theorem separatorDensity_le {L : ℕ} [NeZero L] (hL : 2 < L) :
    ((separatorSites L (logarithmicWidth L)).card : ℝ) / ((L * L : ℕ) : ℝ) ≤
      4 / Real.log ((L * L : ℕ) : ℝ) := by
  let N := L * L
  let b := logarithmicWidth L
  have hLr : 0 ≤ (L : ℝ) := by positivity
  have hNr : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < L * L by nlinarith only [hL])
  have hlog := Real.log_pos hNr
  have hcut : ((separatorSites L b).card : ℝ) ≤ (L : ℝ) * ((L / b : ℕ) + 1 : ℝ) := by
    exact_mod_cast (separatorSites_card_le (L := L) (width := b))
  have hdiv : ((L / b : ℕ) : ℝ) * b ≤ L := by exact_mod_cast Nat.div_mul_le_self L b
  have hb : (b : ℝ) ≤ L := by exact_mod_cast logarithmicWidth_le L
  have hwidth := log_volume_le_width L (by omega)
  apply (div_le_div_iff₀ (zero_lt_one.trans hNr) hlog).2
  change ((separatorSites L b).card : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ)
  calc
    _ ≤ (L : ℝ) * ((L / b : ℕ) + 1 : ℝ) * (2 * (b : ℝ)) := by gcongr
    _ = 2 * (L : ℝ) * (((L / b : ℕ) : ℝ) * b + b) := by ring
    _ ≤ 2 * (L : ℝ) * ((L : ℝ) + L) := by gcongr
    _ = _ := by dsimp [N]; push_cast; ring

/-- All logarithmic-width sweeps, including the multiplications between strips,
have a uniform polynomial cost. -/
theorem stripSweepCost_le {L : ℕ} [NeZero L] {K : Type*}
    (a : TorusVertex L L → (K × K × K × K) → ℂ) (hL : 2 < L) :
    ((tailSiteRows a (logarithmicWidth L)).map
      (fun rows ↦ stripCount L (rows.length + 1) 4 + 1)).sum ≤ 400 * (L * L) ^ 9 := by
  let b := logarithmicWidth L
  let N := L * L
  have hLN : L ≤ N := Nat.le_mul_of_pos_right L (by omega)
  have hN : 1 ≤ N := (show 1 ≤ L by omega).trans hLN
  have hL3 : L + 3 ≤ 2 * N := by omega
  have hl : (tailSiteRows a b).length ≤ N + 1 := by
    simp only [tailSiteRows, List.length_map, bands, List.length_splitLengths]
    have hdiv : L / b ≤ L := Nat.div_le_self _ _
    exact (bandSizes_length_le L b).trans (by omega)
  have hrow (r : List (ZMod L → (K × K × K × K) → ℂ)) (hr : r ∈ tailSiteRows a b) :
      r.length + 1 ≤ b := by
    obtain ⟨band, hband, rfl⟩ := List.mem_map.mp hr
    have hb := band_width (logarithmicWidth_pos (by omega)) hband
    cases band with
    | nil => exact (hb.1 rfl).elim
    | cons i rest => simpa using hb.2
  have he (r : List (ZMod L → (K × K × K × K) → ℂ)) (hr : r ∈ tailSiteRows a b) :
      stripCount L (r.length + 1) 4 + 1 ≤ 134 * N ^ 8 := by
    have hle := hrow r hr
    have ht : 4 ^ (r.length + 1) ≤ 4 * N ^ 2 :=
      (Nat.pow_le_pow_right (by decide) hle).trans (transferSize_le L (by omega))
    have hshort : r.length + 1 + 3 ≤ 2 * N := (Nat.add_le_add_right (hle.trans (logarithmicWidth_le L)) 3).trans hL3
    calc
      _ ≤ N * (2 * N) * (4 * N ^ 2) ^ 3 + 4 * N ^ 2 + 1 := by unfold stripCount; gcongr
      _ = 128 * N ^ 8 + 4 * N ^ 2 + 1 := by ring
      _ ≤ 134 * N ^ 8 := by
        have hpow : N ^ 2 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by decide)
        have hpos : 1 ≤ N ^ 8 := one_le_pow₀ hN
        omega
  let costs := (tailSiteRows a b).map (fun rows ↦ stripCount L (rows.length + 1) 4 + 1)
  have hs : costs.sum ≤ costs.length • (134 * N ^ 8) := by
    apply List.sum_le_length_nsmul
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact he r hr
  change costs.sum ≤ 400 * N ^ 9
  calc
    _ ≤ (N + 1) * (134 * N ^ 8) := by
      rw [nsmul_eq_mul, List.length_map] at hs
      exact hs.trans (Nat.mul_le_mul_right _ hl)
    _ ≤ (2 * N) * (134 * N ^ 8) := Nat.mul_le_mul_right _ (by omega)
    _ = 268 * N ^ 9 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end PEPSProofs.StripLog
