import PEPSProofs.CheckerboardArmRoot
import PEPSProofs.CheckerboardWhiteGenerationActualLayout

/-! Transport the actual recipients and the remote exponent to the certificate chart. -/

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
theorem cbArm_chart_visible (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (cbArmVisible c a black x).image Subtype.val =
      (generationOuterPositions i).toFinset.image (starTorusChart x turns) \ c.removed := by
  intro a black
  ext v
  rw [Finset.mem_sdiff, whiteGeneration_actual_outer hL c x i turns ha]
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    have hne : u.val ≠ x := fun e ↦ u.property.2 (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hu).2
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hb
    exact ⟨⟨hne, b, hb, hv.symm⟩, fun h ↦ u.property.2 (Finset.mem_insert_of_mem h)⟩
  · rintro ⟨⟨hne, b, hb, hv⟩, hl⟩
    have hvw : black v = false := by
      have hb' := checkerboardSevenBlack_adj hEven phase (((TG).mem_neighborFinset x b).mp
        (Finset.mem_sdiff.mp hb).1)
      have hv' := checkerboardSevenBlack_adj hEven phase hv
      rw [cbArm_white hEven phase c hw x hx] at hb'
      dsimp [black]
      exact Bool.eq_false_iff.mpr (fun h ↦ hv' ((Bool.eq_true_of_not_eq_false (Ne.symm hb')).trans h.symm))
    refine Finset.mem_image.mpr ⟨⟨v, hvw, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    · simp [a, Cut.eraseRoot, hne, hl]
    · exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hv.symm⟩⟩

omit [Fact (2 < L)] in
theorem cbArm_chart_count (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (cbArmVisible c a black x ∩ cbArmSelected c a black).card =
      (whiteGeneration_actual_flags c x i turns).count 1 := by
  intro a black
  rw [whiteGeneration_actual_selected_count hL,
    ← Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.image_inter _ _ Subtype.val_injective,
    cbArm_chart_visible hL hEven phase c hw x hx i turns ha J,
    cbArm_selected_image hEven phase c hw x J]
  congr 1
  ext v
  rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_inter, spectators,
    Finset.mem_erase, whiteGeneration_actual_outer hL c x i turns ha]
  exact ⟨fun h ↦ ⟨h.2.2, h.1.1⟩, fun h ↦
    ⟨⟨h.2, c.root_not_removed v (c.selectedEndpoints_profile_pos v h.1)⟩, h.2.1, h.1⟩⟩

def cbArmActive (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) :=
  (generationOuterPositions i).toFinset.filter fun p ↦ starTorusChart x turns p ∉ c.removed

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbArm_chart_inj (hL : 5 ≤ L) (x : TV) (i : Fin 8) (turns : Fin 4) :
    Set.InjOn (starTorusChart x turns) (↑(generationOuterPositions i).toFinset) := by
  intro p hp q hq
  exact starTorusChart_injOn (r := 2) (by omega) x turns
    (activeCase_outer_box i (List.mem_toFinset.mp hp))
    (activeCase_outer_box i (List.mem_toFinset.mp hq))

omit [Fact (2 < L)] in
theorem cbArm_chart_active (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (cbArmVisible c a black x).image Subtype.val =
      (cbArmActive c x i turns).image (starTorusChart x turns) := by
  intro a black
  rw [cbArm_chart_visible hL hEven phase c hw x hx i turns ha J, cbArmActive,
    ← Finset.filter_image (p := fun v ↦ v ∉ c.removed)]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_filter]

omit [Fact (2 < L)] in
@[to_additive]
theorem cbArm_chart_prod (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x)
    {M : Type*} [CommMonoid M] (f : TV → M) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    (∏ v ∈ cbArmVisible c a black x, f v.val) =
      ∏ p ∈ cbArmActive c x i turns, f (starTorusChart x turns p) := by
  intro a black
  rw [← Finset.prod_image Subtype.val_injective.injOn,
    cbArm_chart_active hL hEven phase c hw x hx i turns ha J, Finset.prod_image]
  exact (cbArm_chart_inj hL x i turns).mono (Finset.filter_subset _ _)

omit [Fact (2 < L)] in
theorem cbArm_chart_far (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmFarFactor c a black x = (889 / 1000 : ℚ) ^
      ((c.selected.image Prod.fst).card - 1 - (whiteGeneration_actual_flags c x i turns).count 1) := by
  intro a black
  rw [cbArmFarFactor, cbArm_chart_count hL hEven phase c hw x hx i turns ha J]

def cbArmCutAxes (i : Fin 8) :=
  (Finset.univ.image starSpoke) \ (activeCase i).2.toFinset

omit [Fact (2 < L)] in
theorem cbArm_chart_cut (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns)) :
    c.cutNeighbors x = (cbArmCutAxes i).image (starTorusChart x turns) := by
  ext v
  constructor
  · intro hv
    have hn := (Finset.mem_inter.mp hv).1
    rw [starTorus_neighborFinset (by omega)] at hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
    have he : starTorusChart x turns (starSpoke (j - turns)) = torusOffset x (starSpoke j) := by
      unfold starTorusChart
      rw [starQuarterTurn_spoke, add_sub_cancel]
    rw [← he] at hv ⊢
    refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩)
    exact fun h ↦ (whiteGeneration_actual_cut_spoke (by omega) c x i turns _ ha).mp hv
      (List.mem_toFinset.mp h)
  · intro hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp, hmiss⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (whiteGeneration_actual_cut_spoke (by omega) c x i turns j ha).mpr
      (fun h ↦ hmiss (List.mem_toFinset.mpr h))

local instance cbArmAdjacentDec (p q : ℤ × ℤ) : Decidable (coordinateAdjacent p q) := by
  unfold coordinateAdjacent
  infer_instance

def cbArmHits (arms : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :=
  (arms.filter fun b ↦ coordinateAdjacent b p).card

omit [Fact (2 < L)] in
theorem cbArm_chart_old (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    {p : ℤ × ℤ} (hp : p ∈ generationOuterPositions i) :
    ((c.cutNeighbors x).filter ((TG).Adj (starTorusChart x turns p))).card =
      cbArmHits (cbArmCutAxes i) p := by
  have hbox : ∀ b ∈ cbArmCutAxes i, inOffsetBox 1 b := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hb).1
    exact starSpoke_inOffsetBox j
  rw [cbArm_chart_cut hL c x i turns ha, Finset.filter_image, Finset.card_image_of_injOn]
  · unfold cbArmHits
    congr 1
    refine Finset.filter_congr fun b hb ↦ ((TG).adj_comm _ _).trans ?_
    exact starTorusChart_adj_iff (r := 1) (by omega) x turns (hbox b hb) (activeCase_outer_box i hp)
  · intro b hb q hq
    exact starTorusChart_injOn (r := 1) (by omega) x turns
      (hbox b (Finset.mem_filter.mp hb).1) (hbox q (Finset.mem_filter.mp hq).1)

omit [Fact (2 < L)] in
/-- A single incidence substitution for both kinds of price factors. -/
theorem cbArm_chart_factor (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x)
    (prior : Finset (ℤ × ℤ)) (hprior : prior ⊆ (activeCase i).2.toFinset)
    (f : TV → Bool → ℕ → ℕ → ℕ → ℚ) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let chart := starTorusChart x turns
    (∏ v ∈ cbArmVisible c a black x,
      f v.val (decide (0 < (c.profile v.val).1))
        ((c.cutNeighbors x).filter ((TG).Adj v.val)).card
        ((c.freshNeighbors x).filter ((TG).Adj v.val)).card
        ((prior.image chart).filter ((TG).Adj v.val)).card) =
      ∏ p ∈ cbArmActive c x i turns,
        f (chart p) (decide (chart p ∈ c.selected.image Prod.fst))
          (cbArmHits (cbArmCutAxes i) p) (cbArmHits (activeCase i).2.toFinset p)
          (cbArmHits prior p) := by
  intro a black chart
  rw [cbArm_chart_prod hL hEven phase c hw x hx i turns ha J (fun v ↦
    f v (decide (0 < (c.profile v).1)) ((c.cutNeighbors x).filter ((TG).Adj v)).card
      ((c.freshNeighbors x).filter ((TG).Adj v)).card
      ((prior.image chart).filter ((TG).Adj v)).card)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp' := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have he : decide (0 < (c.profile (chart p)).1) =
      decide (chart p ∈ c.selected.image Prod.fst) :=
    decide_eq_decide.mpr (cbArm_selected_iff c _)
  rw [he, cbArm_chart_old hL c x i turns ha hp', ha,
    whiteGeneration_actual_arm_incidence_card hL x i turns hp' _ (Finset.Subset.refl _),
    whiteGeneration_actual_arm_incidence_card hL x i turns hp' prior hprior]
  rfl

omit [Fact (2 < L)] in
theorem cbArm_chart_matrix (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x)
    (prior : Finset (ℤ × ℤ)) (hprior : prior ⊆ (activeCase i).2.toFinset) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let chart := starTorusChart x turns
    cbArmNearMatrix c a black x (prior.image chart) =
      ∏ p ∈ cbArmActive c x i turns,
        matrixFactor (decide (chart p ∈ c.selected.image Prod.fst))
          (cbArmHits (cbArmCutAxes i) p) (cbArmHits (activeCase i).2.toFinset p)
          (cbArmHits prior p) := by
  exact cbArm_chart_factor hL hEven phase c hw x hx i turns ha J prior hprior
    (fun _ ↦ matrixFactor)

omit [Fact (2 < L)] in
theorem cbArm_chart_scalar (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x)
    (prior : Finset (ℤ × ℤ)) (hprior : prior ⊆ (activeCase i).2.toFinset) (extra : TV → Bool) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    let chart := starTorusChart x turns
    cbArmNear c a black x (prior.image chart) extra =
      ∏ p ∈ cbArmActive c x i turns,
        scalarFactor (decide (chart p ∈ c.selected.image Prod.fst))
          (cbArmHits (cbArmCutAxes i) p) (cbArmHits (activeCase i).2.toFinset p)
          (cbArmHits prior p) (extra (chart p)) := by
  exact cbArm_chart_factor hL hEven phase c hw x hx i turns ha J prior hprior
    (fun v s t k d ↦ scalarFactor s t k d (extra v))

omit [Fact (2 < L)] in
theorem cbArm_chart_omission (hL : 5 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x)
    (prior : Finset (ℤ × ℤ)) (hprior : prior ⊆ (activeCase i).2.toFinset) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let black := checkerboardSevenBlack hEven phase
    cbArmOmitWeight c a black x (prior.image (starTorusChart x turns)) =
      1 / (6 : ℚ) ^ (∑ p ∈ cbArmActive c x i turns, cbArmHits prior p) := by
  intro a black
  rw [cbArmOmitWeight, cbArm_chart_sum hL hEven phase c hw x hx i turns ha J
    (fun v ↦ ((prior.image (starTorusChart x turns)).filter ((TG).Adj v)).card)]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact whiteGeneration_actual_arm_incidence_card hL x i turns
    (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1) prior hprior

def cbArmChildren (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4) (b : ℤ × ℤ) :=
  (cbArmActive c x i turns).filter (coordinateAdjacent b)

omit [Fact (2 < L)] in
theorem cbArm_chart_children (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (b : ℤ × ℤ) (hb : b ∈ (activeCase i).2) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let chart := starTorusChart x turns
    a.freshNeighbors (chart b) = (cbArmChildren c x i turns b).image chart := by
  intro a chart
  ext v
  rw [Cut.freshNeighbors, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  have he : v ∉ a.removed ↔ v ≠ x ∧ v ∉ c.removed := by simp [a, Cut.eraseRoot]
  rw [he]
  constructor
  · rintro ⟨hadj, hne, hl⟩
    have hf : chart b ∈ c.freshNeighbors x := by
      rw [ha]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((whiteGeneration_actual_outer hL c x i turns ha v).mpr
      ⟨hne, chart b, hf, hadj⟩)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hl⟩,
      (whiteGeneration_actual_arm_adj hL x i turns (List.mem_toFinset.mp hp) hb).mp hadj⟩)
  · intro hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp, hinc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
    have hne := ((whiteGeneration_actual_outer hL c x i turns ha _).mp
      (Finset.mem_image_of_mem _ hp)).1
    exact ⟨(whiteGeneration_actual_arm_adj hL x i turns (List.mem_toFinset.mp hp) hb).mpr hinc,
      hne, hl⟩

omit [Fact (2 < L)] in
theorem cbArm_chart_lower (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (prior : Finset (ℤ × ℤ)) (hprior : prior ⊆ (activeCase i).2.toFinset)
    (K : Finset (ℤ × ℤ)) (hK : K ⊆ cbArmActive c x i turns) :
    let chart := starTorusChart x turns
    cbArmLowerWeight c x (prior.image chart) (K.image chart) =
      ∏ p ∈ K, endpointWeight false 1 (cbArmHits (cbArmCutAxes i) p + cbArmHits prior p) := by
  intro chart
  rw [cbArmLowerWeight, Finset.prod_image
    ((cbArm_chart_inj hL x i turns).mono (hK.trans (Finset.filter_subset _ _)))]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp' := List.mem_toFinset.mp (Finset.mem_filter.mp (hK hp)).1
  rw [cbArm_chart_old hL c x i turns ha hp',
    whiteGeneration_actual_arm_incidence_card hL x i turns hp' prior hprior]
  rfl

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbArm_chart_weighted (x : TV) (turns : Fin 4) (F : Finset (ℤ × ℤ))
    (hi : Set.InjOn (starTorusChart x turns) (↑F)) (g : Finset TV → ℝ) :
    let chart := starTorusChart x turns
    cbArmWeighted (F.image chart) g =
      ∑ K ∈ F.powerset.erase ∅, g (K.image chart) / (6 : ℝ) ^ (F.card - K.card) := by
  intro chart
  rw [cbArmWeighted, Finset.card_image_of_injOn hi]
  symm
  refine Finset.sum_bij (fun K _ ↦ K.image chart) ?_ ?_ ?_ ?_
  · intro K hK
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hK
    exact Finset.mem_erase.mpr ⟨fun e ↦ hne (Finset.image_eq_empty.mp e),
      Finset.mem_powerset.mpr (Finset.image_mono chart (Finset.mem_powerset.mp hs))⟩
  · intro K hK M hM he
    exact Finset.image_injOn_powerset_of_injOn hi
      (Finset.mem_erase.mp hK).2 (Finset.mem_erase.mp hM).2 he
  · intro K hK
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hK
    obtain ⟨M, hM, he⟩ := Finset.image_surjOn_powerset (s := F) (f := chart) hs
    exact ⟨M, Finset.mem_erase.mpr ⟨fun h ↦ hne (he.symm.trans (Finset.image_eq_empty.mpr h)), hM⟩, he⟩
  · intro K hK
    rw [Finset.card_image_of_injOn (hi.mono (Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2))]

omit [Fact (2 < L)] in
theorem cbArm_chart_child_sum (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns))
    (J : Inputs c x) (b : ℤ × ℤ) (hb : b ∈ (activeCase i).2) (g : Finset TV → ℝ) :
    let a := c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true
    let chart := starTorusChart x turns
    let children := cbArmChildren c x i turns b
    cbArmWeighted (a.freshNeighbors (chart b)) g =
      ∑ K ∈ children.powerset.erase ∅, g (K.image chart) / (6 : ℝ) ^ (children.card - K.card) := by
  intro a chart children
  rw [cbArm_chart_children hL c x i turns ha J b hb]
  exact cbArm_chart_weighted x turns children
    ((cbArm_chart_inj hL x i turns).mono
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) g

omit [Fact (2 < L)] in
theorem cbArm_chart_root_sum (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns)) (g : Finset TV → ℝ) :
    let arms := (activeCase i).2.toFinset
    cbArmWeighted (c.freshNeighbors x) g =
      ∑ K ∈ arms.powerset.erase ∅,
        g (K.image (starTorusChart x turns)) / (6 : ℝ) ^ (arms.card - K.card) := by
  intro arms
  rw [ha]
  apply cbArm_chart_weighted
  intro p hp q hq
  obtain ⟨j, rfl⟩ := activeCase_arm_spoke i (List.mem_toFinset.mp hp)
  obtain ⟨k, rfl⟩ := activeCase_arm_spoke i (List.mem_toFinset.mp hq)
  exact starTorusChart_injOn (r := 1) (by omega) x turns
    (starSpoke_inOffsetBox j) (starSpoke_inOffsetBox k)

omit [Fact (2 < L)] in
theorem cbArm_chart_pre (hL : 5 ≤ L)
    (c : Cut (TG)) (x : TV) (i : Fin 8) (turns : Fin 4)
    (ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns)) (hx : x ∈ c.selectedEndpoints)
    (b : ℤ × ℤ) (hb : b ∈ (activeCase i).2) :
    (c.cutNeighbors (starTorusChart x turns b)).card =
      ((generationOuterPositions i).toFinset.filter fun p ↦
        coordinateAdjacent b p ∧ starTorusChart x turns p ∈ c.removed).card := by
  rw [whiteGeneration_actual_arm_cutNeighbors hL c x hx i turns ha b hb]
  exact Finset.card_image_of_injOn ((cbArm_chart_inj hL x i turns).mono
    (Finset.filter_subset _ _))

end PEPSProofs.ReadoutBorn
