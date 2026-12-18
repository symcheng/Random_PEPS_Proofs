import PEPSProofs.CheckerboardArmTree
import PEPSProofs.CheckerboardWhiteGenerationMatrixMass

/-! Exact weight of the path with no surviving endpoints. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]


variable {start : Cut G} {arms : Finset V}
  (hsel : arms ⊆ start.selected.image Prod.fst)
  (hind : ∀ v ∈ arms, ∀ u ∈ arms, ¬ G.Adj v u)
  (pick : ∀ r : Finset V, r.Nonempty → ↥r)
  (black : V → Bool) (cost : ℕ → Cut G → ℝ) (hn : ∀ n a, 0 ≤ cost n a)

local notation "T" => cbArmCostTree hsel hind pick black cost hn

def cbArmRebate (start : Cut G) (arms : Finset V) : ℝ :=
  if start.selected.image Prod.fst = arms then
    ∏ a : ↥arms, cbArmBase start a.val / (6 : ℝ) ^ (start.freshNeighbors a.val).card
  else 0

def cbArmUnit (s : ArmContinuation start arms 0) : ℝ :=
  if start.selected.image Prod.fst = arms ∧ (∀ b ∈ s.done, s.inputs b = ∅) then 1 else 0

include hind in
theorem cbArm_unit_le (s : ArmContinuation start arms 0) :
    cbArmUnit s ≤ if s.cut.selected = ∅ then (1 : ℝ) else 0 := by
  unfold cbArmUnit
  split
  · rename_i h
    have he := (s.history.selectedEndpoints_eq_remaining_iff h.1 hind).mpr h.2
    rw [s.done_eq_of_zero, Finset.sdiff_self, Finset.image_eq_empty] at he
    simp [he]
  · split <;> norm_num

theorem cbArm_unit_mass (initial : ArmContinuation start arms (0 + arms.card))
    (hi : initial.done = ∅) :
    (T).prefixMass 0 arms.card initial cbArmUnit = cbArmRebate start arms := by
  by_cases he : start.selected.image Prod.fst = arms
  · let e := ArmContinuation.prefixInputsEquiv start arms hsel hind pick (cbArmBase start)
      (cbArm_base_nonneg start) (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg
      0 arms.card initial
    let path := e.symm fun _ ↦ ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hd : ArmContinuation.scheduledDone arms pick arms.card initial.done = arms :=
      (ArmContinuation.tree_prefix_done start arms hsel hind pick (cbArmBase start)
        (cbArm_base_nonneg start) (T).scalar (T).scalar_nonneg (T).terminal (T).terminal_nonneg
        0 arms.card initial path).symm.trans
          ((T).prefixEndpoint 0 arms.card initial path).done_eq_of_zero
    have hp := ArmContinuation.prefixMass_emptyInputs start arms hsel hind pick
      (cbArmBase start) (cbArm_base_nonneg start) (T).scalar (T).scalar_nonneg
      (T).terminal (T).terminal_nonneg 0 arms.card initial hi (fun _ ↦ 1)
    dsimp only at hp
    rw [hd, hi, Finset.sdiff_empty, mul_one] at hp
    have hu : @cbArmUnit _ _ _ _ _ start arms =
        fun s ↦ if ∀ b ∈ s.done, s.inputs b = ∅ then (1 : ℝ) else 0 := by
      funext s
      simp [cbArmUnit, he]
    rw [hu, cbArmRebate, ite_eq_left he]
    exact hp
  · simp [BlackArmTree.prefixMass, cbArmUnit, he, cbArmRebate]

theorem cbArm_matrix_rebate (initial : ArmContinuation start arms (0 + arms.card))
    (hi : initial.done = ∅) :
    (T).matrixMass (0 + arms.card) initial + cbArmRebate start arms =
      (T).prefixMass 0 arms.card initial (fun s ↦ cost 0 s.cut + cbArmUnit s) := by
  rw [BlackArmTree.matrixMass_eq_prefixMass,
    ← cbArm_unit_mass hsel hind pick black cost hn initial hi]
  simp only [BlackArmTree.prefixMass, mul_add, Finset.sum_add_distrib]
  rfl

def cbArmProduct (c : Cut G) (black : V → Bool) (x : V) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) : ℝ :=
  let a := c.eraseRoot x J hJ true
  (∏ b ∈ J, cbArmBase a b) *
    ((∏ v : WhiteArmRecipients a black, (endpointWeight false (c.profile v.val).1 (c.profile v.val).2 : ℝ)) *
      ∏ v : WhiteArmRecipients a black,
        (matrixFactor (decide (0 < (c.profile v.val).1))
          ((c.cutNeighbors x).filter (G.Adj v.val)).card
          ((c.freshNeighbors x).filter (G.Adj v.val)).card
          (J.filter (G.Adj v.val)).card : ℝ))

/-- Use the actual terminal cuts in the matrix comparison. The correction for
an isolated root is the full weight of the unique all-omitted path. -/
theorem cbArm_matrix_product (c : Cut G) (hw : c.blackSelected black = ∅)
    (hc : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) (hd : ∀ v, G.degree v ≤ 4)
    (hs : J ⊆ (c.eraseRoot x J hJ true).selected.image Prod.fst)
    (hi : ∀ v ∈ J, ∀ u ∈ J, ¬ G.Adj v u)
    (hstop : ∀ a : Cut G, a.BlackStar black → cost 0 a ≤ (generalStopPrice a black : ℝ))
    (s : ArmContinuation (c.eraseRoot x J hJ true) J (0 + J.card)) (he : s.done = ∅) :
    (cbArmCostTree hs hi pick black cost hn).matrixMass (0 + J.card) s +
      cbArmRebate (c.eraseRoot x J hJ true) J ≤ cbArmProduct c black x J hJ := by
  let a := c.eraseRoot x J hJ true
  let r := cbArmCostTree hs hi pick black cost hn
  rw [cbArm_matrix_rebate hs hi pick black cost hn s he]
  refine prefixMass_le_whiteArm_full_factors c black hw hc x hx J hJ hd hs hi pick
    (cbArmBase a) (cbArm_base_nonneg a) r.scalar r.scalar_nonneg r.terminal r.terminal_nonneg
    (fun y ↦ cost 0 y.cut + cbArmUnit y) ?_ s he
  intro y
  have hy := ArmContinuation.complete_white c black hw hc x hx J hJ y
  have hys : y.cut.BlackStar black := by simp [Cut.BlackStar, hy]
  rw [whiteArmFullStop, Rat.cast_add]
  refine add_le_add (hstop _ hys) ?_
  simpa only [apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one] using cbArm_unit_le hi y

theorem cbArm_matrix_initial (c : Cut G) (hw : c.blackSelected black = ∅)
    (hc : ∀ {v b}, G.Adj v b → black v ≠ black b) (x : V) (hx : black x = false)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) (hd : ∀ v, G.degree v ≤ 4)
    (hs : J ⊆ (c.eraseRoot x J hJ true).selected.image Prod.fst)
    (hi : ∀ v ∈ J, ∀ u ∈ J, ¬ G.Adj v u)
    (hstop : ∀ a : Cut G, a.BlackStar black → cost 0 a ≤ (generalStopPrice a black : ℝ)) :
    let a := c.eraseRoot x J hJ true
    (cbArmCostTree hs hi pick black cost hn).matrixMass J.card (ArmContinuation.initial a J) ≤
      cbArmProduct c black x J hJ - cbArmRebate a J := by
  intro a
  have bound (n : ℕ) (en : n = 0 + J.card)
      (s : ArmContinuation a J n) (he : s.done = ∅) :
      (cbArmCostTree hs hi pick black cost hn).matrixMass n s + cbArmRebate a J ≤
        cbArmProduct c black x J hJ := by
    subst n
    exact cbArm_matrix_product pick black cost hn c hw hc x hx J hJ hd hs hi hstop s he
  exact le_sub_iff_add_le.mpr (bound _ (Nat.zero_add _).symm _ rfl)

end PEPSProofs.ReadoutBorn
