import PEPSProofs.CheckerboardLayoutExit

/-! Identify the rotated white stars and the selected-site factors in each exit. -/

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

def cbOuterLegs (i : Fin 8) (b : Pt) :=
  (generationOuterPositions i).filter fun p ↦ (Layout.adjacent p).contains b

set_option maxHeartbeats 2000000 in
theorem cbTable_white_star (i : Fin 8) (b : Pt) (hb : b ∈ (activeCase i).2)
    (ys : List Pt) (hy : ys ∈ (cbOuterLegs i b).sublists) (hne : ys ≠ []) :
    cbTableStar false b ys := by
  have h : ((activeCase i).2.all fun a ↦ (cbOuterLegs i a).sublists.all fun zs ↦
      decide (zs ≠ [] → cbTableStar false a zs)) = true := by
    fin_cases i <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h b hb) ys hy) hne

theorem cbChild_seed (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (b : Pt) (hb : b ∈ (activeCase i).2) (ys : List Pt) (hy : ys ∈ (cbChildPoints c x i turns b).sublists) (hne : ys ≠ []) :
    cbArmSource false (starTorusChart x turns b) (ys.toFinset.image (starTorusChart x turns)) =
      (cbSeed b (ys.map (cbTableLabel c x i turns)) : ℝ) := by
  have hs : (cbChildPoints c x i turns b).Sublist (cbOuterLegs i b) := by
    have hl : (cbTableLive c x i turns).Sublist (generationOuterPositions i) :=
      List.filter_sublist
    unfold cbChildPoints cbOuterLegs
    convert hl.filter (fun p ↦ (Layout.adjacent p).contains b) using 1
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp [cbTable_adjacent]
  have hm := List.mem_sublists.mpr ((List.mem_sublists.mp hy).trans hs)
  have he : (ys.map (cbTableLabel c x i turns)).map Layout.spot = ys := by
    rw [List.map_map]
    exact List.map_id _
  rw [cbSeed, he]
  exact cbTable_source_star x turns false b ys hne (cbTable_white_star i b hb ys hm hne)

omit [Fact (2 < L)] in
theorem cbLabel_beq (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (p q : Pt) :
    (cbTableLabel c x i turns p == cbTableLabel c x i turns q) = true ↔ p = q := by
  let u := cbTableLabel c x i turns p
  let v := cbTableLabel c x i turns q
  change ((p == q) && ((Layout.state u == Layout.state v) &&
    ((Layout.old u == Layout.old v) && (Layout.incident u == Layout.incident v)))) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · exact fun h ↦ h.1
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩

omit [Fact (2 < L)] in
theorem cbLabel_mem (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (p : Pt) (ys : List Pt) :
    (ys.map (cbTableLabel c x i turns)).contains (cbTableLabel c x i turns p) = true ↔ p ∈ ys := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.contains_cons, Bool.or_eq_true,
      cbLabel_beq, ih, List.mem_cons]

omit [Fact (2 < L)] in
theorem cbChild_placed (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset)
    (b : Pt) (ys : List Pt) (hy : ys ∈ (cbChildPoints c x i turns b).sublists) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmNear c a black x (prior.toFinset.image (starTorusChart x turns))
      (fun v ↦ decide (v ∈ ys.toFinset.image (starTorusChart x turns))) =
      cbPlaced (cbTableSites i (whiteGeneration_actual_flags c x i turns)) prior (ys.map (cbTableLabel c x i turns)) := by
  intro a black
  have hs := (cbChild_active c x i turns b ys hy).2
  rw [cbTable_near hL hEven phase c hw x hx i turns ha J prior hprior, cbPlaced, cbTable_active,
    List.map_map, List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun p hp ↦ ?_
  have hmem : starTorusChart x turns p ∈ ys.toFinset.image (starTorusChart x turns) ↔ p ∈ ys := by
    constructor
    · intro h
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
      have hp' : p ∈ generationOuterPositions i := (List.mem_filter.mp hp).1
      have he' := cbArm_chart_inj hL x i turns (Finset.mem_filter.mp (hs hq)).1
        (List.mem_toFinset.mpr hp') he
      exact he' ▸ List.mem_toFinset.mp hq
    · exact fun h ↦ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h)
  apply congrArg (cbSiteScalar (cbTableLabel c x i turns p) prior)
  apply Bool.eq_iff_iff.mpr
  change decide (starTorusChart x turns p ∈ ys.toFinset.image (starTorusChart x turns)) = true ↔ _
  rw [decide_eq_true_eq, cbLabel_mem, hmem]

omit [Fact (2 < L)] in
theorem cbChild_idle (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmNear c a black x (prior.toFinset.image (starTorusChart x turns)) (fun _ ↦ false) =
      cbIdle (cbTableSites i (whiteGeneration_actual_flags c x i turns)) prior := by
  exact cbTable_near hL hEven phase c hw x hx i turns ha J prior hprior (fun _ ↦ false)

end PEPSProofs.ReadoutBorn
