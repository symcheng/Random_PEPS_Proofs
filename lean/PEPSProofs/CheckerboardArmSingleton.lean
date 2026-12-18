import PEPSProofs.CheckerboardArmExit

/-! The singleton matrix comparison with both corrections on the torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

omit [Fact (2 < L)] in
theorem cbArm_singleton_start (c : Cut (TG)) (x : TV) (J : Inputs c x) (hs : spectators c x = ∅) :
    (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true).selected.image Prod.fst = J.val := by
  simp [Cut.eraseRoot, cbArm_no_spectators c x hs, Finset.image_image, Function.comp_def]

omit [Fact (2 < L)] in
theorem cbArm_singleton_empty (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hs : spectators c x = ∅) (he : J.val = ∅) :
    cbArmBranchPrice hEven phase R B d c hw x hx J pick = 0 := by
  let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
  have ha : a.selected = ∅ := Finset.image_eq_empty.mp ((cbArm_singleton_start c x J hs).trans he)
  have h := cbArm_branch hEven phase c hw x hx J
  have hy (n : ℕ) (hn : n = 0) (s : ArmContinuation a J.val n) (hcut : s.cut = a) :
      cbArmTreePrice h.1 h.2.1 pick (checkerboardSevenBlack hEven phase)
        (cbArmCost R B d J.val.card) (cbArm_cost_nonneg R B d J.val.card) n s = 0 := by
    subst n
    rw [cbArmTreePrice, Fintype.sum_empty, add_zero]
    change (Real.sqrt (cbArmCost R B d J.val.card 0 s.cut)) ^ 2 = 0
    rw [hcut, cbArmCost, cbArm_error_empty _ _ _ _ ha, mul_zero, Real.sqrt_zero, zero_pow (by decide)]
  exact hy J.val.card (Finset.card_eq_zero.mpr he) (ArmContinuation.initial a _) rfl

omit [Fact (2 < L)] in
theorem cbArm_singleton_prefix {a : Cut (TG)} {arms : Finset TV}
    (hs : arms ⊆ a.selected.image Prod.fst)
    (hi : ∀ v ∈ arms, ∀ u ∈ arms, ¬ (TG).Adj v u)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (black : TV → Bool) (cost : ℕ → Cut (TG) → ℝ) (hn : ∀ n a, 0 ≤ cost n a)
    (ha : a.selected.image Prod.fst = arms) (k n : ℕ) (en : n = 1 + k)
    (initial : ArmContinuation a arms n) (he : initial.done = ∅) :
    let done := ArmContinuation.scheduledDone arms pick k ∅
    ∃ s : ArmContinuation a arms 1, s.done = done ∧ (∀ v ∈ s.done, s.inputs v = ∅) ∧
      cbArmMatrixTotal hs hi pick black cost hn n initial =
        (cbArmCostTree hs hi pick black cost hn).matrixMass n initial +
        (∏ v : ↥done, cbArmBase a v.val / (6 : ℝ) ^ (a.freshNeighbors v.val).card) *
          (cbArmExtra a (pick (arms \ s.done) s.remaining_nonempty).val *
            cbArmInput s.cut (pick (arms \ s.done) s.remaining_nonempty).val true (cost 0)) := by
  subst n
  have h := cbArm_isolated_matrix hs hi pick black cost hn k initial he ha
  dsimp only at h
  rw [he, Finset.sdiff_empty] at h
  exact h

/-- At an isolated root the all-empty path is removed, and precisely one
prefix receives the extra last-arm charge on its nonempty children. -/
theorem cbArm_torus_singleton (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r)
    (hd : 10 < d) (hstop : ∀ j < d, ∀ a : Cut (TG), a.BlackStar (checkerboardSevenBlack hEven phase) →
      cbArmError R B j a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hs : spectators c x = ∅) (hne : J.val ≠ ∅) :
    let black := checkerboardSevenBlack hEven phase
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let h := cbArm_branch hEven phase c hw x hx J
    let cost := cbArmCost R B d J.val.card
    let hn := cbArm_cost_nonneg R B d J.val.card
    let done := ArmContinuation.scheduledDone J.val pick (J.val.card - 1) ∅
    ∃ b : TV, J.val \ done = {b} ∧
      cbArmMatrixTotal h.1 h.2.1 pick black cost hn J.val.card (ArmContinuation.initial a J.val) ≤
        cbArmProduct c black x J.val (Finset.mem_powerset.mp J.property) -
          (∏ v : ↥J.val, cbArmBase a v.val / (6 : ℝ) ^ (a.freshNeighbors v.val).card) +
          (∏ v : ↥done, cbArmBase a v.val / (6 : ℝ) ^ (a.freshNeighbors v.val).card) *
            (cbArmExtra a b * cbArmWeighted (a.freshNeighbors b) (cbArmWhiteWeight c done)) := by
  intro black a h cost hn done
  have ha := cbArm_singleton_start c x J hs
  have hj := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨s, hdone, he, hp⟩ := cbArm_singleton_prefix h.1 h.2.1 pick black cost hn ha
    (J.val.card - 1) J.val.card (by omega) (ArmContinuation.initial a J.val) rfl
  let b := pick (J.val \ s.done) s.remaining_nonempty
  have hlast : J.val \ s.done = {b.val} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨b.property, fun v hv ↦
      Finset.card_le_one.mp s.count_remaining.le v hv b.val b.property⟩
  refine ⟨b.val, by rw [← show s.done = done from hdone]; exact hlast, ?_⟩
  rw [hp]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (cbArm_extra_nonneg a b.val))
    (Finset.prod_nonneg fun v _ ↦ div_nonneg (cbArm_base_nonneg a v.val) (by positivity)))
  · have hm := cbArm_torus_product hEven phase R B d c hw x hx J pick hd hstop
    dsimp only at hm
    rw [cbArmRebate, ite_eq_left ha] at hm
    exact hm
  · have hw' := cbArm_last_white hEven phase R B d c hw x hx J hd hstop hs s he b
    dsimp only at hw'
    rw [congrArg (cbArmWhiteWeight c) hdone] at hw'
    exact hw'

end PEPSProofs.ReadoutBorn
