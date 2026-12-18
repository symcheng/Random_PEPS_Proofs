import PEPSProofs.CheckerboardEightLeaves
import PEPSProofs.CheckerboardEightSingleton

/-! Replace the chosen core and its complement by statistics of the entire
closed neighborhood. Any additional true leaves can only increase this bound. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

def leafLog : ℝ := Real.log leafBase - (910557 + 10 - 226113) / 10000000

def premiumLog : ℝ := Real.log leafPremium - 139423 / 10000000

def totalLog (n e m t u : ℕ) : ℝ :=
  logFee n e m + t * leafLog + u * premiumLog

theorem correction_nonneg : 0 ≤ leafLog ∧ 0 ≤ premiumLog := by
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 128 / 105)
  have hp := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have he : 2 * Real.log leafPremium = Real.log (5 / 4) := by
    simpa only [leafPremium, Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)] using
      (Real.log_pow leafPremium 2).symm
  constructor
  · unfold leafLog leafBase
    linarith
  unfold premiumLog
  linarith

theorem cost_eq (n e m t u : ℕ) :
    blockFee n e m * leafFee t u = Real.exp (totalLog (n+t) (e+t) (m+u) t u) := by
  have hb : 0 < leafBase := zero_lt_one.trans_le leaf_constants.1
  have hp : 0 < leafPremium := zero_lt_one.trans_le leaf_constants.2.1
  unfold blockFee leafFee totalLog leafLog premiumLog
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  unfold logFee
  push_cast
  ring

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : Finset V :=
  W.filter fun v ↦ readoutEightEarlierDegree G W v = 1

def neighborhoodLog (G : SimpleGraph V) [DecidableRel G.Adj] (K W : Finset V) : ℝ :=
  totalLog W.card (readoutEightInducedEdgeCount G W) (W ∩ K).card
    (leaves G W).card (leaves G W ∩ K).card

theorem neighborhood_bound (K W C : Finset V) (hc : C ⊆ W)
    (ht : ∀ u ∈ W \ C, readoutEightEarlierDegree G W u = 1)
    (he : readoutEightInducedEdgeCount G C + (W \ C).card = readoutEightInducedEdgeCount G W) :
    blockFee C.card (readoutEightInducedEdgeCount G C) (C ∩ K).card *
      leafFee (W \ C).card ((W \ C) ∩ K).card ≤ Real.exp (neighborhoodLog G K W) := by
  have hm : (C ∩ K).card + ((W \ C) ∩ K).card = (W ∩ K).card := by
    have h : (W \ C) ∩ K = (W ∩ K) \ (C ∩ K) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [h, Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right hc)
  have hn : C.card + (W \ C).card = W.card :=
    (Nat.add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hc)
  have hl : W \ C ⊆ leaves G W :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, ht v hv⟩
  rw [cost_eq, hn, he, hm, Real.exp_le_exp]
  unfold neighborhoodLog totalLog
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hl)) correction_nonneg.1))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.inter_subset_inter_right hl))) correction_nonneg.2)

end PEPSProofs.ReadoutBorn.CheckerboardEight
