import PEPSProofs.CheckerboardEightContact
import PEPSProofs.CheckerboardNinePaid

/-! Ordinary singleton costs. K is the whole color allowed for measurements,
so the true history may occupy fewer sites. The rounding charge is per core site. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open scoped ENNReal
open TNLean.PEPS (IncidentEdge)
open CheckerboardNine (Paid)

def logFee (n e m : ℕ) : ℝ :=
  ((910557 + 10) * (n : ℝ) + 139423 * m - 226113 * e) / 10000000

def blockFee (n e m : ℕ) : ℝ := Real.exp (logFee n e m)

theorem block_add (n e m n' e' m' : ℕ) :
    blockFee n e m * blockFee n' e' m' = blockFee (n + n') (e + e') (m + m') := by
  unfold blockFee logFee
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

def taylorFive (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120

theorem lower_fourth {n e m : ℕ} (h : 0 ≤ logFee n e m) :
    taylorFive (4 * logFee n e m) ≤ blockFee n e m ^ 4 := by
  unfold blockFee
  rw [← Real.exp_nat_mul]
  norm_num
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (by positivity) 6)
  norm_num [taylorFive, Finset.sum_range_succ, Nat.factorial]

theorem single_bound {i m : ℕ} (hi : 2 ≤ i) (hj : i ≤ 4) (hm : m ≤ 1) :
    inverseFourth (2 * (8 : ℝ) ^ i) * inverseFourth ((2 - (m : ℝ)) * 8 ^ i) ≤
      blockFee 1 i m ^ 4 := by
  have hn : 0 ≤ logFee 1 i m := by
    have h : (i : ℝ) ≤ 4 := by exact_mod_cast hj
    unfold logFee
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine le_trans ?_ (lower_fourth hn)
  interval_cases i <;> interval_cases m <;> norm_num [inverseFourth, taylorFive, logFee]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ} {H K R : Finset V}

omit [Fintype V] in
theorem rows_le (hD : 8 ≤ D) (hHK : H ⊆ K) (v : V) (i : ℕ) :
    (if v ∈ K then 1 else 2) * 8 ^ i ≤ (if v ∈ H then 1 else 2) * D ^ i := by
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hD i)
  by_cases hv : v ∈ H
  · simp [hv, hHK hv]
  simp only [hv, ↓reduceIte]
  split <;> decide

theorem paid_single (hD : 8 ≤ D) (hHK : H ⊆ K) (y : H → Fin 2) (B : Finset V)
    (v : V) (hv : v ∉ R) (F : Finset (IncidentEdge G v))
    (hF : ReadoutEightClosedLegs G v R F) (hi : 2 ≤ F.card) (hj : F.card ≤ 4) :
    Paid G D H y B R (R ∪ {v}) (blockFee 1 F.card (({v} : Finset V) ∩ K).card) := by
  let m := (({v} : Finset V) ∩ K).card
  have hm : m ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton _)
  have he : (((if v ∈ K then 1 else 2 : ℕ) * 8 ^ F.card : ℕ) : ℝ) =
      (2 - (m : ℝ)) * 8 ^ F.card := by
    by_cases h : v ∈ K <;> norm_num [h, m]
  have hn : 4 < 8 ^ F.card :=
    lt_of_lt_of_le (by decide : 4 < 8 ^ 2) (Nat.pow_le_pow_right (by decide) hi)
  have hf : 4 < (if v ∈ K then 1 else 2) * 8 ^ F.card := by split <;> omega
  have hu : 4 < 2 * 8 ^ F.card := by omega
  have hd : D ≠ 0 := by omega
  have ha := fourth_closed hd H y B v hv F hF hf (rows_le hD hHK v _)
  have hz := fourth_closed hd ∅ (fun _ ↦ 0) Finset.univ v hv F hF hu
    (by simpa using rows_le hD (Finset.Subset.refl (∅ : Finset V)) v F.card)
  rw [Finset.union_singleton]
  refine ⟨_, _, ha, hz, ?_⟩
  rw [mul_comm, he, ← ENNReal.ofReal_mul
    (zero_le_one.trans (inverseFourth_one_le (by exact_mod_cast hu))),
    ← ENNReal.ofReal_pow (show 0 ≤ blockFee 1 F.card m from (Real.exp_pos _).le)]
  push_cast
  exact ENNReal.ofReal_le_ofReal (single_bound hi hj hm)

end PEPSProofs.ReadoutBorn.CheckerboardEight
