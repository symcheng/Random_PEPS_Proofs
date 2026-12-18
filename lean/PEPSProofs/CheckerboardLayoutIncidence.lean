import PEPSProofs.CheckerboardLayoutCosts

/-! Identify chart incidences with the count fields in actual table sites. -/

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

theorem cbTable_adjacent (b p : Pt) :
    b ∈ Layout.adjacent p ↔ coordinateAdjacent b p := by
  change b ∈ [(p.1 + 1, p.2 + 0), (p.1 + 0, p.2 + 1), (p.1 + -1, p.2 + 0),
    (p.1 + 0, p.2 + -1)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, Prod.ext_iff, coordinateAdjacent]
  grind

theorem cbTable_incident (i : Fin 8) (p : Pt) (f : ℕ) (b : Pt) :
    b ∈ Layout.incident (Layout.label (activeCase i).2 p f) ↔
      b ∈ (activeCase i).2 ∧ coordinateAdjacent b p := by
  change b ∈ (activeCase i).2.filter (fun v ↦ (Layout.adjacent p).contains v) ↔ _
  simp [cbTable_adjacent]

theorem cbTable_hits (i : Fin 8) (p : Pt) (f : ℕ)
    (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset) :
    Layout.hits (Layout.label (activeCase i).2 p f) prior = cbArmHits prior.toFinset p := by
  let arms := Layout.incident (Layout.label (activeCase i).2 p f)
  have hn : (activeCase i).2.Nodup := by fin_cases i <;> decide +kernel
  have ha : arms.Nodup := hn.filter (fun v ↦ (Layout.adjacent p).contains v)
  change (arms.filter (fun b ↦ prior.contains b)).length = _
  rw [← List.toFinset_card_of_nodup (ha.filter _), cbArmHits]
  apply congrArg Finset.card
  ext b
  simp only [arms, List.mem_toFinset, List.mem_filter, cbTable_incident, List.contains_iff_mem,
    Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦
    ⟨⟨List.mem_toFinset.mp (hprior (List.mem_toFinset.mpr h.1)), h.2⟩, h.1⟩⟩

omit [Fact (2 < L)] in
theorem cbTable_pre (hL : 5 ≤ L) (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (hx : x ∈ c.selectedEndpoints) (b : Pt) (hb : b ∈ (activeCase i).2) :
    (c.cutNeighbors (starTorusChart x turns b)).card = cbPre (cbTableSites i (whiteGeneration_actual_flags c x i turns)) b := by
  have hn : (generationOuterPositions i).Nodup := by fin_cases i <;> decide +kernel
  rw [cbArm_chart_pre hL c x i turns ha hx b hb, cbPre, cbTable_labels, List.filter_map,
    List.length_map, ← List.toFinset_card_of_nodup (hn.filter _)]
  apply congrArg Finset.card
  ext p
  by_cases hp : p ∈ generationOuterPositions i
  · simp only [List.mem_toFinset, Finset.mem_filter, List.mem_filter, Function.comp_apply,
      Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, (cbTable_flag c x i turns p hp).2]
    simp [cbTableLabel, cbTable_incident, hb, hp, and_comm]
  · simp [hp]

omit [Fact (2 < L)] in
theorem cbTable_omit (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmOmitWeight c a black x (prior.toFinset.image (starTorusChart x turns)) =
      cbOmitted (cbTableSites i (whiteGeneration_actual_flags c x i turns)) prior := by
  intro a black
  obtain ⟨hn, he⟩ := cbTable_live c x i turns
  rw [cbArm_chart_omission hL hEven phase c hw x hx i turns ha J prior.toFinset hprior,
    cbOmitted, cbTable_active, List.map_map, ← List.sum_toFinset _ hn, he]
  apply congrArg (fun n : ℕ ↦ 1 / (6 : ℚ) ^ n)
  exact Finset.sum_congr rfl fun p _ ↦ (cbTable_hits i p _ prior hprior).symm

omit [Fact (2 < L)] in
theorem cbTable_factors (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset)
    (p : Pt) (hp : p ∈ cbArmActive c x i turns) :
    let v := cbTableLabel c x i turns p
    (Layout.state v == 1) = decide (starTorusChart x turns p ∈ c.selected.image Prod.fst) ∧
    Layout.old v = cbArmHits (cbArmCutAxes i) p ∧
    (Layout.incident v).length = cbArmHits (activeCase i).2.toFinset p ∧
    Layout.hits v prior = cbArmHits prior.toFinset p := by
  intro v
  have hp' := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have hg := cbTable_geometry i p hp' (cbTableFlag c x turns p)
  refine ⟨?_, hg.1, hg.2, cbTable_hits i p _ prior hprior⟩
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact (cbTable_flag c x i turns p hp').1

omit [Fact (2 < L)] in
theorem cbTable_matrix (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmNearMatrix c a black x (prior.toFinset.image (starTorusChart x turns)) =
      ((cbTableActive (cbTableSites i (whiteGeneration_actual_flags c x i turns))).map fun v ↦
        Layout.matrixFactorAt v prior).prod := by
  intro a black
  obtain ⟨hn, he⟩ := cbTable_live c x i turns
  rw [cbArm_chart_matrix hL hEven phase c hw x hx i turns ha J prior.toFinset hprior,
    cbTable_active, List.map_map, ← List.prod_toFinset _ hn, he]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  let v := cbTableLabel c x i turns p
  obtain ⟨hs, ho, hn', hd⟩ := cbTable_factors c x i turns prior hprior p hp
  change _ = matrixFactor (Layout.state v == 1) (Layout.old v) (Layout.incident v).length
    (Layout.hits v prior)
  rw [← hs, ← ho, ← hn', ← hd]

def cbSiteScalar (v : Layout.Site) (prior : List Pt) (selected : Bool) : ℚ :=
  scalarFactor (Layout.state v == 1) (Layout.old v) (Layout.incident v).length
    (Layout.hits v prior) selected

omit [Fact (2 < L)] in
theorem cbTable_near (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (prior : List Pt) (hprior : prior.toFinset ⊆ (activeCase i).2.toFinset)
    (extra : TV → Bool) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmNear c a black x (prior.toFinset.image (starTorusChart x turns)) extra =
      ((cbTableActive (cbTableSites i (whiteGeneration_actual_flags c x i turns))).map fun v ↦
        cbSiteScalar v prior (extra (starTorusChart x turns (Layout.spot v)))).prod := by
  intro a black
  obtain ⟨hn, he⟩ := cbTable_live c x i turns
  rw [cbArm_chart_scalar hL hEven phase c hw x hx i turns ha J prior.toFinset hprior extra,
    cbTable_active, List.map_map, ← List.prod_toFinset _ hn, he]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  let v := cbTableLabel c x i turns p
  obtain ⟨hs, ho, hn', hd⟩ := cbTable_factors c x i turns prior hprior p hp
  change _ = scalarFactor (Layout.state v == 1) (Layout.old v) (Layout.incident v).length
    (Layout.hits v prior) (extra (starTorusChart x turns p))
  rw [← hs, ← ho, ← hn', ← hd]

end PEPSProofs.ReadoutBorn
