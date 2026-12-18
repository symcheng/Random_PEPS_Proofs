import PEPSProofs.CheckerboardGenerationMargin

/-! Matrix continuation and scalar exit at one black arm, including the singleton adjustment. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cbArmBase (c : Cut G) (x : V) : ℝ :=
  if c.freshNeighbors x = ∅ then (detached true (c.profile x).1 (c.profile x).2 : ℝ)
  else (matrixPrice true (c.profile x).1 (c.profile x).2 : ℝ)

def cbArmExtra (c : Cut G) (x : V) : ℝ :=
  if c.freshNeighbors x = ∅ then 0 else
    (signedPrice true (c.profile x).1 (c.profile x).2 : ℝ) -
      (matrixPrice true (c.profile x).1 (c.profile x).2 : ℝ)

def cbArmSurcharge (c : Cut G) (x : V) : ℝ :=
  if spectators c x = ∅ then cbArmExtra c x else 0

def cbArmInput (c : Cut G) (x : V) (keep : Bool) (f : Cut G → ℝ) :=
  ∑ J : Inputs c x, f (c.child x J.val keep) / (inputDivisor c x J : ℝ)

def cbArmExit (c : Cut G) (black : V → Bool) (x : V) (f : Cut G → ℝ) : ℝ :=
  if c.freshNeighbors x = ∅ ∨ spectators c x = ∅ then 0 else
    (scalarPrice true (c.profile x).1 (c.profile x).2 : ℝ) *
      (cbWardSpectatorFactor c black x * cbArmInput c x false f)

theorem cbArm_rows_factor (o t : ℕ) : (0 : ℝ) ≤ 1 - 1 / (rows true o t : ℝ) := by
  have h : 1 ≤ rows true o t := by
    simp only [rows, physicalRows, ite_true, one_mul]
    exact Nat.one_le_pow _ _ (by decide)
  have hh : (1 : ℝ) ≤ rows true o t := by exact_mod_cast h
  exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hh).trans (by norm_num))

theorem cbArm_base_nonneg (c : Cut G) (x : V) : 0 ≤ cbArmBase c x := by
  unfold cbArmBase
  split
  · rw [detached, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    exact mul_nonneg (cbMixed_haar_nonneg _ _ _) (cbArm_rows_factor _ _)
  · exact (cbGeneration_prices_nonneg _ _ _).1

theorem cbArm_extra_nonneg (c : Cut G) (x : V) : 0 ≤ cbArmExtra c x := by
  unfold cbArmExtra
  split
  · exact le_rfl
  · apply sub_nonneg.mpr
    generalize (c.profile x).1 = o
    generalize (c.profile x).2 = t
    by_cases he : o = 1 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := he
      norm_num [signedPrice, matrixPrice]
    have hp := cbGeneration_prices_nonneg true o t
    rw [signedPrice, ite_eq_right he, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_add,
      Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one]
    push_cast
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right hp.1 (le_add_of_nonneg_right (by positivity)))
      (mul_nonneg hp.2 (cbArm_rows_factor o t))

theorem cbArm_surcharge_nonneg (c : Cut G) (x : V) : 0 ≤ cbArmSurcharge c x := by
  unfold cbArmSurcharge
  split
  · exact cbArm_extra_nonneg c x
  · exact le_rfl

theorem cbArm_input_nonneg (c : Cut G) (x : V) (k : Bool)
    {f : Cut G → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ cbArmInput c x k f := by
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (hf _) (by positivity)

theorem cbArm_exit_nonneg (c : Cut G) (black : V → Bool) (x : V)
    {f : Cut G → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ cbArmExit c black x f := by
  unfold cbArmExit
  split
  · exact le_rfl
  · exact mul_nonneg (cbGeneration_prices_nonneg _ _ _).2
      (mul_nonneg (cbWard_spectator_nonneg c black x) (cbArm_input_nonneg c x false hf))

theorem cbArm_input_sum (c : Cut G) (x : V) (k : Bool) (f : Cut G → ℝ) :
    cbArmInput c x k f = ∑ J ∈ (c.freshNeighbors x).powerset,
      f (c.child x J k) / (6 : ℝ) ^ ((c.freshNeighbors x).card - J.card) := by
  simp only [cbArmInput, inputDivisor, Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [← Finset.sum_coe_sort]

theorem cbArm_input_detached (c : Cut G) (x : V) (f : Cut G → ℝ)
    (he : c.freshNeighbors x = ∅) : cbArmInput c x true f = f (c.fullDeletion x) := by
  rw [cbArm_input_sum, he, Finset.powerset_empty, Finset.sum_singleton]
  simp only [Cut.fullDeletion, he, Nat.sub_self, pow_zero, div_one]

theorem cbArm_update (c : Cut G) (black : V → Bool) (x : V) (hb : black x = true)
    {f : Cut G → ℝ} (hf : ∀ a, 0 ≤ f a) :
    cbGenerationUpdate c black x f =
      (Real.sqrt ((cbArmBase c x + cbArmSurcharge c x) * cbArmInput c x true f) +
        Real.sqrt (cbArmExit c black x f)) ^ 2 := by
  have hn : 0 ≤ (cbArmBase c x + cbArmSurcharge c x) * cbArmInput c x true f :=
    mul_nonneg (add_nonneg (cbArm_base_nonneg c x) (cbArm_surcharge_nonneg c x))
      (cbArm_input_nonneg _ _ _ hf)
  by_cases he : c.freshNeighbors x = ∅ ∨ spectators c x = ∅
  · rw [cbArmExit, ite_eq_left he, Real.sqrt_zero, add_zero, Real.sq_sqrt hn]
    by_cases hd : c.freshNeighbors x = ∅
    · rw [cbArm_input_detached c x f hd]
      simp [cbGenerationUpdate, cbArmBase, cbArmSurcharge, cbArmExtra, hd, hb]
    · have hs := he.resolve_left hd
      simp only [cbGenerationUpdate, cbGenerationStep, cbArmBase, cbArmSurcharge, cbArmExtra,
        hd, hs, hb, ite_false, ite_true, add_sub_cancel, cbArmInput]
  · obtain ⟨hd, hs⟩ := not_or.mp he
    rw [cbArmExit, ite_eq_right he]
    simp only [cbGenerationUpdate, cbGenerationStep, cbGenerationCharge, cbArmBase,
      cbArmSurcharge, cbWardSpectatorFactor, cbArmInput, hd, hs, hb, ite_false, ite_true, add_zero]

end PEPSProofs.ReadoutBorn
