import PEPSProofs.CheckerboardNineWindow
import PEPSProofs.ReadoutDeletionEightShapeTorusWord

/-! Only windows in the two-step neighborhood contribute. The bound
is proportional to the support size, uniformly in the torus area. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem free_score : score (fun _ ↦ 2) = 0 := by
  let w : ReadoutEightWindow := fun _ ↦ 2
  have hz : (terms w).all (fun t ↦ decide (t.1 = 0)) = true := by unfold w; decide +kernel
  have hc : correction w = 0 := by unfold w; decide +kernel
  have hs : ((terms w).map exactLog).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [exactLog, of_decide_eq_true (List.all_eq_true.mp hz t ht), Int.cast_zero, zero_mul]
  change score w = 0
  rw [score, hc, hs]
  norm_num

theorem torus_score {L : ℕ} [NeZero L] [Fact (1 < L)] (S : Finset (TorusVertex L L))
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (hn : 2 ≤ S.card) :
    (∑ x, score (readoutEightTorusWord S x)) ≤ (S.card : ℝ) * (25 / 1000000) := by
  have hs : ∑ x, score (readoutEightTorusWord S x) =
      ∑ x ∈ readoutEightActiveWindows S, score (readoutEightTorusWord S x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [readoutEight_torusWord_eq_free_of_not_active S x hx, free_score]
  rw [hs]
  refine le_trans (Finset.sum_le_sum fun x _ ↦
    window_score _ (readoutEight_torusWord_valid S hS hn x)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((readoutEightActiveWindows S).card : ℝ) ≤ 25 * (S.card : ℝ) := by
    exact_mod_cast card_readoutEightActiveWindows_le S
  linarith only [hc]

/-- Allow the weaker existing polygon certificate at z=46/125.
Changing z costs at most two factors of 739/736 per site and
a constant when b ≤ 2n+2. -/
theorem size_base :
    976 / 1000 * Real.exp (25 / 1000000) * (739 / 736) ^ 2 *
      ((1 + (75195 / 100000) * (469 / 10000)) /
        (1 + (75195 / 100000) * (35118 / 1000000))) < 993 / 1000 := by
  have h := Real.add_one_le_exp (-(25 / 1000000))
  rw [Real.exp_neg] at h
  have he : Real.exp (25 / 1000000) ≤ (-(25 / 1000000) + 1)⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos _) (by norm_num)).mpr h
  linarith only [he]

theorem torus_decay {L : ℕ} [NeZero L] [Fact (1 < L)] (S : Finset (TorusVertex L L))
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (hn : 2 ≤ S.card)
    {b : ℕ} (hb : b ≤ 2 * S.card + 2) :
    (976 / 1000 : ℝ) ^ S.card * Real.exp (∑ x, score (readoutEightTorusWord S x)) *
      (739 / 736) ^ b *
      ((1 + (75195 / 100000) * (469 / 10000)) /
        (1 + (75195 / 100000) * (35118 / 1000000))) ^ S.card ≤
      (739 / 736) ^ 2 * (993 / 1000) ^ S.card := by
  have he := Real.exp_le_exp.mpr (torus_score S hS hn)
  rw [Real.exp_nat_mul] at he
  have hc := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 739 / 736) hb
  rw [pow_add, pow_mul] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) size_base.le S.card) (by positivity : (0 : ℝ) ≤ (739 / 736) ^ 2))
  rw [mul_pow, mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hc (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  ring

end PEPSProofs.ReadoutBorn.CheckerboardNine
