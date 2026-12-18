import PEPSProofs.CheckerboardLayoutIncidence

/-! The three active black rates and the detached endpoint match the evaluated grid. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

local notation "Pt" => ℤ × ℤ

theorem cbBlack_grid (t : ℕ) (ht : t < 3) :
    Layout.black t = matrixPrice true 1 t ∧
    Layout.centered true 1 t = signedPrice true 1 t ∧
    (Layout.rates true 1 t).2 = scalarPrice true 1 t ∧ 0 < Layout.black t := by
  have h : ∀ k : Fin 3, Layout.black k.val = matrixPrice true 1 k.val ∧
      Layout.centered true 1 k.val = signedPrice true 1 k.val ∧
      (Layout.rates true 1 k.val).2 = scalarPrice true 1 k.val ∧ 0 < Layout.black k.val := by
    decide +kernel
  exact h ⟨t, ht⟩

theorem cbBlack_closed : Layout.black 3 = detached true 1 3 ∧ 0 < Layout.black 3 := by
  decide +kernel

theorem cbBlack_profile (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (b : Pt) (hb : b ∈ (activeCase i).2) (hj : starTorusChart x turns b ∈ J.val) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let y := starTorusChart x turns b
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    (c.profile y).2 = cbPre outer b ∧ a.profile y = (1, cbPre outer b) ∧
      cbPre outer b + (a.freshNeighbors y).card = 3 := by
  intro a y outer
  have hl := c.root_not_removed x (c.selectedEndpoints_profile_pos x hx)
  have hJ := Finset.mem_powerset.mp J.property
  have hm : a.profile y = (1, (c.profile y).2) :=
    c.whiteRoot_eraseRoot_arm_profile _ hw (checkerboardSevenBlack_adj hEven phase)
      x (cbArm_white hEven phase c hw x hx) hl J.val hJ true hj
  have hs : (c.profile y).1 + (c.profile y).2 = cbPre outer b :=
    (c.profile_sum y).trans (cbTable_pre hL c x i turns ha hx b hb)
  have hf := a.profile_fresh_sum y
  rw [torus_degree_four, hm] at hf
  have hh : a.profile y = ((c.profile y).1 + 1, (c.profile y).2) := by
    unfold a y
    rw [c.profile_eraseRoot_matrix_in_fresh x J.val hJ hl (hJ hj),
      ite_eq_left hj]
  rw [hm, Prod.mk.injEq] at hh
  have ht : (c.profile y).2 = cbPre outer b := by omega
  exact ⟨ht, hm.trans (by rw [ht]), by omega⟩

theorem cbBlack_rates (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (b : Pt) (hb : b ∈ (activeCase i).2) (hj : starTorusChart x turns b ∈ J.val) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let y := starTorusChart x turns b
    let outer := cbTableSites i (whiteGeneration_actual_flags c x i turns)
    let t := cbPre outer b
    cbArmBase a y = (Layout.black t : ℝ) ∧
    cbArmExtra a y = (if t < 3 then (cbExtra outer b : ℝ) else 0) ∧
    cbArmScalarRate a y = (if t < 3 then ((Layout.rates true 1 t).2 : ℝ) else 0) := by
  intro a y outer t
  obtain ⟨_, hp, hf⟩ := cbBlack_profile hL hEven phase c hw x hx i turns ha J b hb hj
  change a.profile y = (1, t) at hp
  change t + (a.freshNeighbors y).card = 3 at hf
  rw [cbArmBase, cbArmExtra, cbArmScalarRate, hp]
  by_cases ht : t < 3
  · have hn : a.freshNeighbors y ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    obtain ⟨hm, he, hs, _⟩ := cbBlack_grid t ht
    have hex : cbExtra outer b = signedPrice true 1 t - matrixPrice true 1 t := by
      exact congrArg₂ (· - ·) he hm
    simp only [ite_eq_right hn, ite_eq_left ht, hex, hm, hs, Rat.cast_sub, and_self]
  · have he : a.freshNeighbors y = ∅ := Finset.card_eq_zero.mp (by omega)
    have h3 : t = 3 := by omega
    simp [he, h3, cbBlack_closed.1]

theorem cbBlack_prod (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hsub : prior.Sublist (activeCase i).2)
    (hJ : prior.toFinset.image (starTorusChart x turns) ⊆ J.val) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    (∏ y ∈ prior.toFinset.image (starTorusChart x turns), cbArmBase a y) =
      (cbBase (cbTableSites i (whiteGeneration_actual_flags c x i turns)) prior : ℝ) := by
  intro a
  have hn : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  have hd : prior.toFinset ⊆ (activeCase i).2.toFinset := fun _ h ↦
    List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp h))
  rw [Finset.prod_image ((cbTable_arm_inj hL x i turns).mono hd), cbBase,
    ← List.prod_toFinset _ (hn.sublist hsub), Rat.cast_prod]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  exact (cbBlack_rates hL hEven phase c hw x hx i turns ha J b
    (List.mem_toFinset.mp (hd hb)) (hJ (Finset.mem_image_of_mem _ hb))).1

end PEPSProofs.ReadoutBorn
