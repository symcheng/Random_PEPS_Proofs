import PEPSProofs.CheckerboardStarTorusGeometry
import PEPSProofs.CheckerboardWhiteGenerationCertificate

/-! Read the active cut and its outer sites in the exact order of the
white-generation certificate. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

private theorem activeCase_of_arity (s t shape : Fin 4)
    (hs : 0 < s.val) (h : s.val + t.val + starArity shape = 4) :
    ∃ c : Fin 8, (activeCase c).1 = (s.val, t.val) ∧
      (activeCase c).2.toFinset = (starRepresentative shape).image starSpoke := by
  have check : ∀ s t shape : Fin 4, 0 < s.val → s.val + t.val + starArity shape = 4 →
      ∃ c : Fin 8, (activeCase c).1 = (s.val, t.val) ∧
        (activeCase c).2.toFinset = (starRepresentative shape).image starSpoke := by
    decide +kernel
  exact check s t shape hs h

private theorem activeCase_outer_eq (c : Fin 8) :
    generationOuterPositions c =
      (((activeCase c).2.flatMap fun b ↦ (List.finRange 4).map fun i ↦ b + starSpoke i).filter
        (· != 0)).eraseDups := by
  fin_cases c <;> decide +kernel

private theorem activeCase_outer_mem (c : Fin 8) (p : ℤ × ℤ) :
    p ∈ generationOuterPositions c ↔
      p ≠ 0 ∧ ∃ b ∈ (activeCase c).2, ∃ i : Fin 4, b + starSpoke i = p := by
  rw [activeCase_outer_eq]
  simp only [List.mem_eraseDups, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, bne_iff_ne]
  exact and_comm

theorem activeCase_arm_spoke (c : Fin 8) {b : ℤ × ℤ} (hb : b ∈ (activeCase c).2) :
    ∃ i : Fin 4, starSpoke i = b := by
  have check : ((activeCase c).2.all fun p ↦ (List.finRange 4).any fun i ↦ starSpoke i == p) = true := by
    fin_cases c <;> decide +kernel
  simpa only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] using
    List.all_eq_true.mp check b hb

theorem activeCase_outer_box (c : Fin 8) {p : ℤ × ℤ} (hp : p ∈ generationOuterPositions c) :
    inOffsetBox 2 p := by
  have check : ((generationOuterPositions c).all fun q ↦ decide (q ∈ integerOffsetBox 2)) = true := by
    fin_cases c <;> decide +kernel
  exact mem_integerOffsetBox.mp (of_decide_eq_true (List.all_eq_true.mp check p hp))

private theorem starQuarterTurn_add_positions (turns : Fin 4) (p q : ℤ × ℤ) :
    starQuarterTurn turns (p + q) = starQuarterTurn turns p + starQuarterTurn turns q := by
  rcases p with ⟨px,py⟩
  rcases q with ⟨qx,qy⟩
  fin_cases turns <;> simp [starQuarterTurn, add_comm]

private theorem chart_offset_spoke {L : ℕ} (x : TorusVertex L L) (turns i : Fin 4) (b : ℤ × ℤ) :
    torusOffset (starTorusChart x turns b) (starSpoke (turns + i)) =
      starTorusChart x turns (b + starSpoke i) := by
  rw [starTorusChart, starTorusChart, starQuarterTurn_add_positions, starQuarterTurn_spoke]
  apply Prod.ext <;> simp [torusOffset, Int.cast_add, add_assoc]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

local notation "V" => TorusVertex L L
local notation "G" => torusGraph L L

private theorem generation_degree_four (hL : 3 ≤ L) (v : V) : (G).degree v = 4 := by
  change ((G).neighborFinset v).card = 4
  rw [starTorus_neighborFinset hL v]
  have hInj : Function.Injective (fun i ↦ torusOffset v (starSpoke i)) := by
    intro i j he
    exact starSpoke_injective (starTorusChart_injOn (r := 1) (by omega) v 0
      (starSpoke_inOffsetBox i) (starSpoke_inOffsetBox j) he)
  rw [Finset.card_image_of_injective _ hInj]
  decide +kernel

omit [DecidableRel (torusGraph L L).Adj] in
private theorem live_of_selected_endpoint (old : Cut G) {x : V} (hx : x ∈ old.selected.image Prod.fst) :
    x ∉ old.removed := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact (old.valid e he).2.1

/-- An actual selected root with surviving input has its complete profile
and its fresh arm set in one of the eight certified geometries. -/
theorem whiteGeneration_actual_case (hL : 3 ≤ L) (old : Cut G) (x : V)
    (hx : x ∈ old.selected.image Prod.fst) (hFresh : (old.freshNeighbors x).Nonempty) :
    ∃ (c : Fin 8) (turns : Fin 4), (activeCase c).1 = old.profile x ∧
      (old.freshNeighbors x) = (activeCase c).2.toFinset.image (starTorusChart x turns) := by
  have hProfile := old.profile_fresh_sum x
  rw [generation_degree_four hL x] at hProfile
  have hPos : 0 < (old.profile x).1 := by
    obtain ⟨⟨v,y⟩, he, hEq⟩ := Finset.mem_image.mp hx
    change v = x at hEq
    subst v
    exact Finset.card_pos.mpr ⟨y, Cut.mem_selectedAt.mpr he⟩
  have hNe := Finset.card_pos.mpr hFresh
  obtain ⟨shape,turns,hShape,hCard⟩ := starTorus_neighbors_classify hL x (old.freshNeighbors x)
    Finset.sdiff_subset hFresh (by omega)
  let s : Fin 4 := ⟨(old.profile x).1, by omega⟩
  let t : Fin 4 := ⟨(old.profile x).2, by omega⟩
  obtain ⟨c,hCase,hArms⟩ := activeCase_of_arity s t shape hPos (by dsimp [s,t]; omega)
  refine ⟨c,turns,hCase,?_⟩
  rw [hArms, Finset.image_image, hShape]
  rfl

/-- The outer sites in the certificate are exactly the sites other than
the root adjacent to at least one surviving arm. This includes deleted sites. -/
theorem whiteGeneration_actual_outer (hL : 5 ≤ L) (old : Cut G) (x : V)
    (c : Fin 8) (turns : Fin 4)
    (hArms : old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns))
    (v : V) :
    v ∈ (generationOuterPositions c).toFinset.image (starTorusChart x turns) ↔
      v ≠ x ∧ ∃ b ∈ old.freshNeighbors x, (G).Adj b v := by
  let chart := starTorusChart x turns
  have hRoot : chart 0 = x := starTorusChart_zero x turns
  have hZero : inOffsetBox 2 (0 : ℤ × ℤ) := by simp [inOffsetBox]
  constructor
  · intro hv
    obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp hv
    have hp' := List.mem_toFinset.mp hp
    obtain ⟨hp0,b,hb,i,hbi⟩ := (activeCase_outer_mem c p).mp hp'
    refine ⟨?_,chart b,?_,?_⟩
    · intro hEq
      exact hp0 (starTorusChart_injOn (r := 2) (by omega) x turns
        (activeCase_outer_box c hp') hZero (hpv.trans (hEq.trans hRoot.symm)))
    · rw [hArms]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
    · apply ((G).mem_neighborFinset _ _).mp
      rw [starTorus_neighborFinset (by omega : 3 ≤ L) (chart b)]
      exact Finset.mem_image.mpr ⟨turns + i, Finset.mem_univ _,
        (chart_offset_spoke x turns i b).trans (congrArg chart hbi |>.trans hpv)⟩
  · rintro ⟨hv,b,hb,hAdj⟩
    rw [hArms] at hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    have hNb := ((G).mem_neighborFinset (chart q) v).mpr hAdj
    rw [starTorus_neighborFinset (by omega : 3 ≤ L) (chart q)] at hNb
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hNb
    let i := j - turns
    have hi : turns + i = j := by simp [i]
    have hChart : chart (q + starSpoke i) = v :=
      (chart_offset_spoke x turns i q).symm.trans (hi.symm ▸ hj)
    refine Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr ((activeCase_outer_mem c _).mpr
      ⟨?_, q, List.mem_toFinset.mp hq, i, rfl⟩),hChart⟩
    intro hq0
    exact hv (hChart.symm.trans ((congrArg chart hq0).trans hRoot))

/-- In a checkerboard coloring the outer sites have the root's color. -/
theorem whiteGeneration_actual_outer_white (hL : 5 ≤ L) (old : Cut G) (x : V)
    (c : Fin 8) (turns : Fin 4)
    (hArms : old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns))
    (black : V → Bool) (hColor : ∀ {u v}, (G).Adj u v → black u ≠ black v)
    (hx : black x = false) {p : ℤ × ℤ} (hp : p ∈ generationOuterPositions c) :
    black (starTorusChart x turns p) = false := by
  let v := starTorusChart x turns p
  obtain ⟨_,b,hb,hAdj⟩ := (whiteGeneration_actual_outer hL old x c turns hArms v).mp
    (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp))
  have hXB := hColor (((G).mem_neighborFinset x b).mp (Finset.mem_sdiff.mp hb).1)
  have hBV := hColor hAdj
  rw [hx] at hXB
  change black v = false
  cases hB : black b <;> cases hV : black v <;> simp_all

/-- The outer flags use ordinary, selected and deleted codes in the
certificate's order. -/
def whiteGeneration_actual_flags (old : Cut G) (x : V) (c : Fin 8) (turns : Fin 4) : List ℕ :=
  (generationOuterPositions c).map fun p ↦
    let v := starTorusChart x turns p
    if v ∈ old.selected.image Prod.fst then 1 else if v ∈ old.removed then 2 else 0

omit [DecidableRel (torusGraph L L).Adj] in
theorem whiteGeneration_actual_flags_length (old : Cut G) (x : V) (c : Fin 8) (turns : Fin 4) :
    (whiteGeneration_actual_flags old x c turns).length = (generationOuterPositions c).length :=
  List.length_map _

omit [DecidableRel (torusGraph L L).Adj] in
theorem whiteGeneration_actual_flags_le (old : Cut G) (x : V) (c : Fin 8) (turns : Fin 4)
    (f : ℕ) (hf : f ∈ whiteGeneration_actual_flags old x c turns) : f ≤ 2 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  dsimp
  split <;> first | decide | (split <;> decide)

omit [DecidableRel (torusGraph L L).Adj] in
/-- A flag is selected exactly when its rotated torus site is an
actual selected endpoint. It is deleted exactly when that site is removed. -/
theorem whiteGeneration_actual_flags_spec (old : Cut G) (x : V) (c : Fin 8) (turns : Fin 4)
    (pf : (ℤ × ℤ) × ℕ)
    (h : pf ∈ (generationOuterPositions c).zip (whiteGeneration_actual_flags old x c turns)) :
    (pf.2 = 1 ↔ starTorusChart x turns pf.1 ∈ old.selected.image Prod.fst) ∧
    (pf.2 = 2 ↔ starTorusChart x turns pf.1 ∈ old.removed) := by
  rw [whiteGeneration_actual_flags, List.zip_map_right, List.zip, List.zipWith_self, List.map_map] at h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  let v := starTorusChart x turns p
  change ((if v ∈ old.selected.image Prod.fst then 1 else if v ∈ old.removed then 2 else 0) = 1 ↔ _) ∧
    ((if v ∈ old.selected.image Prod.fst then 1 else if v ∈ old.removed then 2 else 0) = 2 ↔ _)
  by_cases hSel : v ∈ old.selected.image Prod.fst
  · have hLive := live_of_selected_endpoint old hSel
    simp [v] at hSel hLive
    simp [v,hSel,hLive]
  · by_cases hDel : v ∈ old.removed <;> simp [v] at hSel hDel <;> simp [v,hSel,hDel]

omit [DecidableRel (torusGraph L L).Adj] in
theorem whiteGeneration_actual_flags_ordinary (old : Cut G) (x : V) (c : Fin 8) (turns : Fin 4)
    (pf : (ℤ × ℤ) × ℕ)
    (h : pf ∈ (generationOuterPositions c).zip (whiteGeneration_actual_flags old x c turns)) :
    pf.2 = 0 ↔ starTorusChart x turns pf.1 ∉ old.selected.image Prod.fst ∧
      starTorusChart x turns pf.1 ∉ old.removed := by
  obtain ⟨hSel,hDel⟩ := whiteGeneration_actual_flags_spec old x c turns pf h
  have hCap := whiteGeneration_actual_flags_le old x c turns pf.2 (List.of_mem_zip h).2
  constructor
  · intro hf
    exact ⟨fun hs ↦ by have := hSel.mpr hs; omega, fun hd ↦ by have := hDel.mpr hd; omega⟩
  · rintro ⟨hs,hd⟩
    have h1 := mt hSel.mp hs
    have h2 := mt hDel.mp hd
    omega

omit [DecidableRel (torusGraph L L).Adj] in
/-- The flags count each visible selected endpoint once. -/
theorem whiteGeneration_actual_selected_count (hL : 5 ≤ L) (old : Cut G) (x : V)
    (c : Fin 8) (turns : Fin 4) :
    (whiteGeneration_actual_flags old x c turns).count 1 =
      ((old.selected.image Prod.fst) ∩
        (generationOuterPositions c).toFinset.image (starTorusChart x turns)).card := by
  let chart := starTorusChart x turns
  let selected := old.selected.image Prod.fst
  let spots := generationOuterPositions c
  have hNodup : spots.Nodup := by
    dsimp [spots]
    fin_cases c <;> decide +kernel
  rw [whiteGeneration_actual_flags, List.count_eq_countP, List.countP_map]
  have hFlag : ∀ p : ℤ × ℤ,
      ((if chart p ∈ selected then (1 : ℕ) else if chart p ∈ old.removed then 2 else 0) == 1) =
        decide (chart p ∈ selected) := by
    intro p
    by_cases hs : chart p ∈ selected
    · simp [hs]
    · by_cases hd : chart p ∈ old.removed <;> simp [hs, hd]
  change spots.countP (fun p ↦ (if chart p ∈ selected then (1 : ℕ) else
    if chart p ∈ old.removed then 2 else 0) == 1) = (selected ∩ spots.toFinset.image chart).card
  simp only [hFlag]
  rw [← List.Nodup.card_eq_countP hNodup]
  have hImage : (spots.toFinset.filter fun p ↦ chart p ∈ selected).image chart =
      selected ∩ spots.toFinset.image chart := by
    rw [← Finset.filter_image (p := fun v ↦ v ∈ selected)]
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [← hImage]
  symm
  apply Finset.card_image_of_injOn
  intro p hp q hq hEq
  exact starTorusChart_injOn (r := 2) (by omega) x turns
    (activeCase_outer_box c (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1))
    (activeCase_outer_box c (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)) hEq

omit [DecidableRel (torusGraph L L).Adj] in
/-- The old spectators outside the arm neighborhood supply exactly the
exponent of the far-spectator factor in the certificate. -/
theorem whiteGeneration_actual_far_count (hL : 5 ≤ L) (old : Cut G) (x : V)
    (hx : x ∈ old.selected.image Prod.fst) (c : Fin 8) (turns : Fin 4) :
    (((old.selected.image Prod.fst).erase x) \
        ((generationOuterPositions c).toFinset.image (starTorusChart x turns))).card =
      (old.selected.image Prod.fst).card - 1 - (whiteGeneration_actual_flags old x c turns).count 1 := by
  let visible := (generationOuterPositions c).toFinset.image (starTorusChart x turns)
  have hNot : x ∉ visible := by
    intro h
    obtain ⟨p,hp,hEq⟩ := Finset.mem_image.mp h
    have hp' := List.mem_toFinset.mp hp
    have hZero : inOffsetBox 2 (0 : ℤ × ℤ) := by simp [inOffsetBox]
    exact ((activeCase_outer_mem c p).mp hp').1 (starTorusChart_injOn (r := 2) (by omega) x turns
      (activeCase_outer_box c hp') hZero (hEq.trans (starTorusChart_zero x turns).symm))
  have hInter : (old.selected.image Prod.fst).erase x ∩ visible = old.selected.image Prod.fst ∩ visible := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_,hs⟩,hv⟩ ↦ ⟨hs,hv⟩,
      fun ⟨hs,hv⟩ ↦ ⟨⟨fun he ↦ hNot (he ▸ hv), hs⟩, hv⟩⟩
  change (((old.selected.image Prod.fst).erase x) \ visible).card = _
  rw [Finset.card_sdiff, Finset.card_erase_of_mem hx, Finset.inter_comm visible, hInter]
  exact congrArg _ (whiteGeneration_actual_selected_count hL old x c turns).symm

omit [DecidableRel (torusGraph L L).Adj] in
/-- The rotated chart preserves each bond between a certified outer
site and a fresh arm. -/
theorem whiteGeneration_actual_arm_adj (hL : 5 ≤ L) (x : V) (c : Fin 8) (turns : Fin 4)
    {p b : ℤ × ℤ} (hp : p ∈ generationOuterPositions c) (hb : b ∈ (activeCase c).2) :
    (G).Adj (starTorusChart x turns b) (starTorusChart x turns p) ↔ coordinateAdjacent b p := by
  obtain ⟨i,rfl⟩ := activeCase_arm_spoke c hb
  exact starTorusChart_adj_iff (r := 1) (by omega) x turns (starSpoke_inOffsetBox i)
    (activeCase_outer_box c hp)

/-- Every axial neighbor of the root missing from the canonical arm set
is already deleted. -/
theorem whiteGeneration_actual_cut_spoke (hL : 3 ≤ L) (old : Cut G) (x : V)
    (c : Fin 8) (turns i : Fin 4)
    (hArms : old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns)) :
    starTorusChart x turns (starSpoke i) ∈ old.cutNeighbors x ↔ starSpoke i ∉ (activeCase c).2 := by
  let chart := starTorusChart x turns
  have hNeighbor : chart (starSpoke i) ∈ (G).neighborFinset x := by
    rw [starTorus_neighborFinset hL x]
    refine Finset.mem_image.mpr ⟨turns + i, Finset.mem_univ _, ?_⟩
    change torusOffset x (starSpoke (turns + i)) = torusOffset x (starQuarterTurn turns (starSpoke i))
    rw [starQuarterTurn_spoke]
  have hCut : chart (starSpoke i) ∈ old.cutNeighbors x ↔ chart (starSpoke i) ∉ old.freshNeighbors x := by
    simp only [Cut.cutNeighbors, Cut.freshNeighbors, Finset.mem_inter, Finset.mem_sdiff, hNeighbor,
      true_and, not_not]
  rw [hCut,hArms]
  apply not_congr
  constructor
  · intro h
    obtain ⟨p,hp,hEq⟩ := Finset.mem_image.mp h
    have hp' := List.mem_toFinset.mp hp
    obtain ⟨j,rfl⟩ := activeCase_arm_spoke c hp'
    have he := starTorusChart_injOn (r := 1) (by omega) x turns
      (starSpoke_inOffsetBox j) (starSpoke_inOffsetBox i) hEq
    rwa [← he]
  · intro hi
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi)

private local instance generationCoordinateAdjacentDec (p q : ℤ × ℤ) : Decidable (coordinateAdjacent p q) := by
  unfold coordinateAdjacent
  infer_instance

/-- The processed arms incident to an outer site have the same count
before and after reduction modulo the torus. -/
theorem whiteGeneration_actual_arm_incidence_card (hL : 5 ≤ L) (x : V) (c : Fin 8) (turns : Fin 4)
    {p : ℤ × ℤ} (hp : p ∈ generationOuterPositions c) (arms : Finset (ℤ × ℤ))
    (hArms : arms ⊆ (activeCase c).2.toFinset) :
    ((arms.image (starTorusChart x turns)).filter fun b ↦ (G).Adj (starTorusChart x turns p) b).card =
      (arms.filter fun b ↦ coordinateAdjacent b p).card := by
  rw [Finset.filter_image]
  have hFilter : (arms.filter fun b ↦ (G).Adj (starTorusChart x turns p) (starTorusChart x turns b)) =
      (arms.filter fun b ↦ coordinateAdjacent b p) := by
    apply Finset.filter_congr
    intro b hb
    exact ((G).adj_comm _ _).trans
      (whiteGeneration_actual_arm_adj hL x c turns hp (List.mem_toFinset.mp (hArms hb)))
  rw [hFilter]
  apply Finset.card_image_of_injOn
  intro b hb d hd hEq
  obtain ⟨i,rfl⟩ := activeCase_arm_spoke c (List.mem_toFinset.mp (hArms (Finset.mem_filter.mp hb).1))
  obtain ⟨j,rfl⟩ := activeCase_arm_spoke c (List.mem_toFinset.mp (hArms (Finset.mem_filter.mp hd).1))
  exact starTorusChart_injOn (r := 1) (by omega) x turns
    (starSpoke_inOffsetBox i) (starSpoke_inOffsetBox j) hEq

/-- An arm's already deleted neighbors are exactly the adjacent outer
positions with a deleted torus image. -/
theorem whiteGeneration_actual_arm_cutNeighbors (hL : 5 ≤ L) (old : Cut G) (x : V)
    (hx : x ∈ old.selected.image Prod.fst) (c : Fin 8) (turns : Fin 4)
    (hArms : old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns))
    (b : ℤ × ℤ) (hb : b ∈ (activeCase c).2) :
    old.cutNeighbors (starTorusChart x turns b) = ((generationOuterPositions c).toFinset.filter
      fun p ↦ coordinateAdjacent b p ∧ starTorusChart x turns p ∈ old.removed).image
      (starTorusChart x turns) := by
  let chart := starTorusChart x turns
  have hFresh : chart b ∈ old.freshNeighbors x := by
    rw [hArms]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
  ext v
  rw [Cut.cutNeighbors, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hAdj,hDel⟩
    have hNe : v ≠ x := fun he ↦ live_of_selected_endpoint old hx (he ▸ hDel)
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ((whiteGeneration_actual_outer hL old x c turns hArms v).mpr
      ⟨hNe,chart b,hFresh,hAdj⟩)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,
      (whiteGeneration_actual_arm_adj hL x c turns (List.mem_toFinset.mp hp) hb).mp hAdj,hDel⟩,rfl⟩
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp,hAdj,hDel⟩ := Finset.mem_filter.mp hp
    exact ⟨(whiteGeneration_actual_arm_adj hL x c turns (List.mem_toFinset.mp hp) hb).mpr hAdj,hDel⟩

end PEPSProofs.CheckerboardWhiteGeneration
