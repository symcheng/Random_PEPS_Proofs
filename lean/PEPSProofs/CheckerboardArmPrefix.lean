import PEPSProofs.CheckerboardArmCorrection
import PEPSProofs.CheckerboardArmWeights
import PEPSProofs.CheckerboardWhiteGenerationSingletonMass

/-! Unprocessed arms retain their original profile and legal inputs along every matrix prefix. -/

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
  {n : ℕ}

include hsel in
theorem cbArm_remaining (s : ArmContinuation start arms n) :
    arms \ s.done ⊆ s.cut.selectedEndpoints := by
  intro b hb
  obtain ⟨ha, hd⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hsel ha)
  exact Finset.mem_image_of_mem Prod.fst (s.history.selected_edge_of_not_done he hd)

include hsel in
theorem cbArm_before_last (s : ArmContinuation start arms (n + 2)) (b : V) :
    spectators s.cut b ≠ ∅ := by
  intro he
  have hs : arms \ s.done ⊆ {b} := by
    intro a ha
    refine Finset.mem_singleton.mpr (by_contra fun h ↦ ?_)
    have hm : a ∈ spectators s.cut b := Finset.mem_erase.mpr ⟨h, cbArm_remaining hsel s ha⟩
    rw [he] at hm
    exact Finset.notMem_empty a hm
  have hc := Finset.card_le_card hs
  rw [s.count_remaining, Finset.card_singleton] at hc
  omega

include hind in
theorem cbArm_fresh (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done)) :
    s.cut.freshNeighbors b.val = start.freshNeighbors b.val := by
  exact s.history.freshNeighbors_eq_of_not_adj b.val (hind b.val (Finset.mem_sdiff.mp b.property).1)

include hsel hind in
theorem cbArm_profile (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done)) :
    s.cut.profile b.val = start.profile b.val := by
  have hy := cbArm_remaining hsel s b.property
  exact s.history.profile_eq_of_not_adj b.val
    (s.cut.root_not_removed _ (s.cut.selectedEndpoints_profile_pos _ hy))
    (hind b.val (Finset.mem_sdiff.mp b.property).1)

include hsel hind in
theorem cbArm_price_invariant (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done)) :
    cbArmBase s.cut b.val = cbArmBase start b.val ∧
    cbArmExtra s.cut b.val = cbArmExtra start b.val := by
  simp only [cbArmBase, cbArmExtra, cbArm_fresh hind s b, cbArm_profile hsel hind s b, and_self]

theorem cbArm_step_cut (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done))
    (J : Inputs start b.val) :
    (s.step b J hsel hind).cut = s.cut.child b.val J.val true := by
  let I := (Function.update s.inputs b.val J.val) b.val
  have he : I = J.val := Function.update_self ..
  have hi : I ⊆ s.cut.freshNeighbors b.val := by
    rw [he, cbArm_fresh hind s b]
    exact Finset.mem_powerset.mp J.property
  exact (s.cut.child_eq_eraseRoot b.val I hi true).symm.trans
    (congrArg (fun K ↦ s.cut.child b.val K true) he)

theorem cbArm_prefix_input (s : ArmContinuation start arms (n + 1)) (b : ↥(arms \ s.done))
    (f : Cut G → ℝ) (m : ℝ) :
    (∑ J : Inputs start b.val, m / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - J.val.card) *
      f (s.step b J hsel hind).cut) = m * cbArmInput s.cut b.val true f := by
  simp_rw [cbArm_step_cut hsel hind]
  rw [cbArm_input_sum, cbArm_fresh hind s b, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun J _ ↦ by ring

variable
  (scalar : ∀ n, ArmContinuation start arms (n + 1) → ℝ)
  (hs : ∀ n s, 0 ≤ scalar n s)
  (terminal : ArmContinuation start arms 0 → ℝ)
  (ht : ∀ s, 0 ≤ terminal s)

local notation "R" => ArmContinuation.tree start arms hsel hind pick
  (cbArmBase start) (cbArm_base_nonneg start) scalar hs terminal ht

def cbArmBonus (n : ℕ) (s : ArmContinuation start arms (n + 1)) (J : (R).Choice n s) : ℝ :=
  let b := pick (arms \ s.done) s.remaining_nonempty
  let K : Inputs start b.val := J
  cbArmSurcharge s.cut b.val / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - K.val.card)

theorem cbArm_bonus_nonneg (n : ℕ) (s : ArmContinuation start arms (n + 1)) (J : (R).Choice n s) :
    0 ≤ cbArmBonus hsel hind pick scalar hs terminal ht n s J := by
  dsimp only [cbArmBonus]
  exact div_nonneg (cbArm_surcharge_nonneg _ _) (by positivity)

local notation "W" => cbArmBonus hsel hind pick scalar hs terminal ht
local notation "N" => cbArm_bonus_nonneg hsel hind pick scalar hs terminal ht

theorem cbArm_bonus_zero (n : ℕ) (s : ArmContinuation start arms (n + 2))
    (J : (R).Choice (n + 1) s) : (W) (n + 1) s J = 0 := by
  simp only [cbArmBonus, cbArmSurcharge, ite_eq_right (cbArm_before_last hsel s _), zero_div]

theorem cbArm_adjusted_input (s : ArmContinuation start arms (n + 1)) (f : Cut G → ℝ) :
    let b := pick (arms \ s.done) s.remaining_nonempty
    (cbArmAdjusted R W N).pullback n s (fun y ↦ f y.cut) =
      (cbArmBase s.cut b.val + cbArmSurcharge s.cut b.val) * cbArmInput s.cut b.val true f := by
  intro b
  rw [(cbArm_price_invariant hsel hind s b).1, ← cbArm_prefix_input hsel hind s b f]
  change (∑ J : Inputs start b.val,
    (cbArmBase start b.val / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - J.val.card) +
      cbArmSurcharge s.cut b.val / (6 : ℝ) ^ ((start.freshNeighbors b.val).card - J.val.card)) *
        f (s.step b J hsel hind).cut) = _
  simp only [add_div]

theorem cbArm_last_cost (s : ArmContinuation start arms 1) (f : Cut G → ℝ)
    (he : ∀ y, terminal y = f y.cut) :
    let b := pick (arms \ s.done) s.remaining_nonempty
    cbArmLastCost R W s =
      if spectators s.cut b.val = ∅ then cbArmExtra start b.val * cbArmInput s.cut b.val true f else 0 := by
  intro b
  change (∑ J : Inputs start b.val, cbArmSurcharge s.cut b.val /
    (6 : ℝ) ^ ((start.freshNeighbors b.val).card - J.val.card) * terminal (s.step b J hsel hind)) = _
  simp_rw [he]
  rw [cbArm_prefix_input hsel hind s b f, cbArmSurcharge, (cbArm_price_invariant hsel hind s b).2]
  split <;> simp

theorem cbArm_last_omission (s : ArmContinuation start arms 1)
    (hstart : start.selected.image Prod.fst = arms) (f : Cut G → ℝ)
    (he : ∀ y, terminal y = f y.cut) :
    let b := pick (arms \ s.done) s.remaining_nonempty
    cbArmLastCost R W s =
      if ∀ a ∈ s.done, s.inputs a = ∅ then cbArmExtra start b.val * cbArmInput s.cut b.val true f else 0 := by
  intro b
  have hr : arms \ s.done = {b.val} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.count_remaining
    have hb : b.val = a := Finset.mem_singleton.mp (ha ▸ b.property)
    rw [hb, ha]
  have hsp : spectators s.cut b.val = ∅ ↔ ∀ a ∈ s.done, s.inputs a = ∅ := by
    rw [← s.history.selectedEndpoints_eq_remaining_iff hstart hind]
    conv_rhs => rhs; rw [hr]
    unfold spectators
    rw [Finset.erase_eq_empty_iff]
    have hm : b.val ∈ s.cut.selected.image Prod.fst := cbArm_remaining hsel s b.property
    exact ⟨fun h ↦ h.resolve_left fun hp ↦ Finset.notMem_empty b.val (hp ▸ hm), Or.inr⟩
  rw [cbArm_last_cost hsel hind pick scalar hs terminal ht s f he, if_congr hsp rfl rfl]

theorem cbArm_last_old (s : ArmContinuation start arms 1)
    (hold : ∃ a ∈ start.selectedEndpoints, a ∉ arms) :
    cbArmLastCost R W s = 0 := by
  let b := pick (arms \ s.done) s.remaining_nonempty
  obtain ⟨a, ha, hn⟩ := hold
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
  have hne : e.1 ≠ b.val := fun h ↦ hn (h.symm ▸ (Finset.mem_sdiff.mp b.property).1)
  have hspec : spectators s.cut b.val ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨e.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _
      (s.history.selected_edge_of_not_done he (fun h ↦ hn (s.history.done_subset h)))⟩⟩
  dsimp only [b] at hspec
  unfold cbArmLastCost
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  simp only [cbArmBonus, cbArmSurcharge, ite_eq_right hspec, zero_div, zero_mul]

theorem cbArm_singleton_correction (k : ℕ) (initial : ArmContinuation start arms (1 + k))
    (hi : initial.done = ∅) (hstart : start.selected.image Prod.fst = arms)
    (f : Cut G → ℝ) (he : ∀ y, terminal y = f y.cut) :
    let done := ArmContinuation.scheduledDone arms pick k initial.done \ initial.done
    ∃ s : ArmContinuation start arms 1, s.done = done ∧ (∀ a ∈ s.done, s.inputs a = ∅) ∧
      (R).prefixMass 1 k initial (cbArmLastCost R W) =
        (∏ a : ↥done, cbArmBase start a.val / (6 : ℝ) ^ (start.freshNeighbors a.val).card) *
          (cbArmExtra start (pick (arms \ s.done) s.remaining_nonempty).val *
            cbArmInput s.cut (pick (arms \ s.done) s.remaining_nonempty).val true f) := by
  intro done
  let e := ArmContinuation.prefixInputsEquiv start arms hsel hind pick
    (cbArmBase start) (cbArm_base_nonneg start) scalar hs terminal ht 1 k initial
  let empty : ArmContinuation.PrefixInputAssignments start arms pick 1 k initial :=
    fun _ ↦ ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let s := (R).prefixEndpoint 1 k initial (e.symm empty)
  have hd : s.done = done := by
    have hp := ArmContinuation.tree_prefix_done start arms hsel hind pick
      (cbArmBase start) (cbArm_base_nonneg start) scalar hs terminal ht 1 k initial (e.symm empty)
    unfold done
    rw [Finset.sdiff_eq_self_of_disjoint (by rw [hi]; simp)]
    exact hp
  refine ⟨s, hd, ?_, ?_⟩
  · rw [hd]
    intro a ha
    exact congrArg (fun u ↦ (u ⟨a, ha⟩).val) (e.apply_symm_apply empty)
  · let g (y : ArmContinuation start arms 1) :=
      let b := (pick (arms \ y.done) y.remaining_nonempty).val
      cbArmExtra start b * cbArmInput y.cut b true f
    have hh : cbArmLastCost R W = fun y ↦ if ∀ a ∈ y.done, y.inputs a = ∅ then g y else 0 :=
      funext fun y ↦ cbArm_last_omission hsel hind pick scalar hs terminal ht y hstart f he
    rw [hh]
    exact ArmContinuation.prefixMass_emptyInputs start arms hsel hind pick
      (cbArmBase start) (cbArm_base_nonneg start) scalar hs terminal ht 1 k initial hi g

end PEPSProofs.ReadoutBorn
