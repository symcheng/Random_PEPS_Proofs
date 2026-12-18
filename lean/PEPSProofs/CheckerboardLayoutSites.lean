import PEPSProofs.CheckerboardLayoutSource

/-! Identify the active list and the scalar output of a successful forest calculation. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L


def cbTableFlag (c : Cut (TG)) (x : TV) (turns : Fin 4) (p : ℤ × ℤ) :=
  let v := starTorusChart x turns p
  if v ∈ c.selected.image Prod.fst then 1 else if v ∈ c.removed then 2 else 0

def cbTableLabel (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (p : ℤ × ℤ) :=
  Layout.label (activeCase i).2 p (cbTableFlag c x turns p)

omit [Fact (2 < L)] in
theorem cbTable_labels (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) :
    cbTableSites i (whiteGeneration_actual_flags c x i turns) =
      (generationOuterPositions i).map (cbTableLabel c x i turns) := by
  rw [cbTableSites, whiteGeneration_actual_flags, List.zip_map_right, List.zip,
    List.zipWith_self, List.map_map, List.map_map]
  rfl

omit [Fact (2 < L)] in
theorem cbTable_flag (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (p : ℤ × ℤ)
    (hp : p ∈ generationOuterPositions i) :
    let label := cbTableLabel c x i turns p
    let v := starTorusChart x turns p
    (Layout.state label = 1 ↔ v ∈ c.selected.image Prod.fst) ∧
      (Layout.state label = 2 ↔ v ∈ c.removed) := by
  apply whiteGeneration_actual_flags_spec c x i turns (p, cbTableFlag c x turns p)
  rw [whiteGeneration_actual_flags, List.zip_map_right, List.zip, List.zipWith_self, List.map_map]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

def cbTableLive (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) :=
  (generationOuterPositions i).filter fun p ↦ decide (starTorusChart x turns p ∉ c.removed)

omit [Fact (2 < L)] in
theorem cbTable_active (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) :
    cbTableActive (cbTableSites i (whiteGeneration_actual_flags c x i turns)) =
      (cbTableLive c x i turns).map (cbTableLabel c x i turns) := by
  rw [cbTableActive, cbTable_labels, List.filter_map, cbTableLive]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, bne_iff_ne, ne_eq, decide_eq_true_eq,
    (cbTable_flag c x i turns p hp).2]

omit [Fact (2 < L)] in
theorem cbTable_live (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) :
    (cbTableLive c x i turns).Nodup ∧ (cbTableLive c x i turns).toFinset = cbArmActive c x i turns := by
  have hn : (generationOuterPositions i).Nodup := by fin_cases i <;> decide +kernel
  refine ⟨hn.filter _, ?_⟩
  ext p
  simp [cbTableLive, cbArmActive]

theorem cbTable_geometry (i : Fin 8) (p : ℤ × ℤ) (hp : p ∈ generationOuterPositions i) (f : ℕ) :
    let site := Layout.label (activeCase i).2 p f
    Layout.old site = cbArmHits (cbArmCutAxes i) p ∧
      (Layout.incident site).length = cbArmHits (activeCase i).2.toFinset p := by
  have h : ((generationOuterPositions i).all fun q ↦
      let site := Layout.label (activeCase i).2 q 0
      decide (Layout.old site = cbArmHits (cbArmCutAxes i) q ∧
        (Layout.incident site).length = cbArmHits (activeCase i).2.toFinset q)) = true := by
    fin_cases i <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem cbTable_zero_hits (v : Layout.Site) : Layout.hits v [] = 0 := by
  change ((Layout.incident v).filter (fun b ↦ ([] : List (ℤ × ℤ)).contains b)).length = 0
  simp

omit [Fact (2 < L)] in
theorem cbTable_scalar (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (p : ℤ × ℤ)
    (hp : p ∈ generationOuterPositions i) :
    Layout.scalarFactorAt (cbTableLabel c x i turns p) [] =
      scalarFactor (decide (starTorusChart x turns p ∈ c.selected.image Prod.fst))
        (cbArmHits (cbArmCutAxes i) p) (cbArmHits (activeCase i).2.toFinset p) 0 false := by
  let v := cbTableLabel c x i turns p
  have hs : (Layout.state v == 1) = decide (starTorusChart x turns p ∈ c.selected.image Prod.fst) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact (cbTable_flag c x i turns p hp).1
  have h := cbTable_geometry i p hp (cbTableFlag c x turns p)
  change scalarFactor (Layout.state v == 1) (Layout.old v) (Layout.incident v).length
    (Layout.hits v []) false = _
  rw [hs, cbTable_zero_hits, ← h.1, ← h.2]
  rfl

omit [Fact (2 < L)] in
theorem cbTable_old (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmNear c a black x ∅ (fun _ ↦ false) =
      cbTableOld (cbTableSites i (whiteGeneration_actual_flags c x i turns)) := by
  intro a black
  have h := cbArm_chart_scalar hL hEven phase c hw x hx i turns ha J ∅
    (Finset.empty_subset _) (fun _ ↦ false)
  simp only [Finset.image_empty, cbArmHits, Finset.filter_empty, Finset.card_empty] at h
  refine h.trans ?_
  obtain ⟨hn, he⟩ := cbTable_live c x i turns
  rw [cbTableOld, cbTable_active, List.map_map, ← List.prod_toFinset _ hn, he]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact (cbTable_scalar c x i turns p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).symm

/-- Equality with the scalar output of the actual evaluator, including
remote spectators. The singleton price later ignores this output. -/
theorem cbTable_source (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (data : List Layout.Branch × ℚ)
    (hrun : Layout.runForest (activeCase i).2
      (cbTableSites i (whiteGeneration_actual_flags c x i turns))
      (decide (spectators c x = ∅)) = some data) :
    cbRootScalarRatio c (checkerboardSevenBlack hEven phase) x =
      (data.2 : ℝ) * cbLayoutFar c ((whiteGeneration_actual_flags c x i turns).count 1) := by
  let J := cbArmFullInputs c x
  have hn := cbTable_old hL hEven phase c hw x hx i turns ha J
  have hm := cbArm_chart_far hL hEven phase c hw x hx i turns ha J
  dsimp only [J, cbArmFullInputs] at hn hm
  rw [cbRootScalarRatio, cbTable_black_sum hL c x i turns ha, hn, hm,
    cbTable_source_output _ _ _ data hrun, Rat.cast_mul]
  rfl

/-- The remaining comparison for one sublist of retained arms. Match the
matrix and the emissions before rounding. Rows and emissions may be reversed. -/
def cbTableRaw (c : Cut (TG)) (black : TV → Bool) (x : TV) (J : Inputs c x)
    (pick : ∀ r : Finset TV, r.Nonempty → ↥r) (row : Layout.Branch) (far : ℚ) : Prop :=
  Layout.count row = J.val.card ∧
  ∃ (m : ℚ) (s : Fin J.val.card → ℚ),
    cbArmLocalMatrix c black x J pick ≤ (m : ℝ) ∧ Layout.matrix row = Layout.ceil m ∧
    (Layout.emissions row).Perm (List.ofFn fun i ↦ Layout.ceil (s i)) ∧
    ∀ i, cbArmLocalLayer c black x J pick i ≤ (s i : ℝ) * far

def cbTableBranches (black : TV → Bool) : Prop :=
  ∀ (c : Cut (TG)), c.blackSelected black = ∅ →
    (∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) →
    ∀ x ∈ c.selected.image Prod.fst, ∀ (i : Fin 8) (turns : Fin 4),
      (activeCase i).1 = c.profile x →
      c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns) →
      let flags := whiteGeneration_actual_flags c x i turns
      ∀ data, Layout.runForest (activeCase i).2 (cbTableSites i flags)
        (decide (spectators c x = ∅)) = some data →
        ∃ row : Inputs c x → Layout.Branch, data.1.Perm (Finset.univ.toList.map row) ∧
          ∀ J, ∃ pick : ∀ r : Finset TV, r.Nonempty → ↥r,
            cbTableRaw c black x J pick (row J) (cbLayoutFar c (flags.count 1))

theorem cbTable_comparison (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (h : cbTableBranches (checkerboardSevenBlack hEven phase)) :
    cbTableComparison (checkerboardSevenBlack hEven phase) := by
  intro c hw hf x hx i turns hp ha flags data hrun
  refine ⟨?_, fun _ ↦ (cbTable_source hL hEven phase c hw x hx i turns ha data hrun).le⟩
  obtain ⟨row, hr, hmatch⟩ := h c hw hf x hx i turns hp ha data hrun
  refine ⟨row, hr, fun J ↦ ?_⟩
  obtain ⟨pick, hc, m, s, hm, hm', he, hs⟩ := hmatch J
  have hfar : 0 ≤ cbLayoutFar c (flags.count 1) := pow_nonneg (by decide +kernel : 0 ≤ Layout.far) _
  exact ⟨pick, cbCell_input_raw c _ x J pick (row J) _ hfar hc m hm hm' s he hs⟩

end PEPSProofs.ReadoutBorn
