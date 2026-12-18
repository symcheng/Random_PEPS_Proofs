import PEPSProofs.ReadoutContourCountRankedPlacement
import PEPSProofs.ReadoutContourCountPerimeterPartition

/-! Record the actual hole words at the occupied ranks of their left
anchors. A support of size `n` has exactly `n` optional slots. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

abbrev BoxEmptyComponent (S : Finset (SquareLatticeVertex w h)) :=
  ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent

def extendRankedCode {n : ℕ} (code : Fin n → Option RelativeBoxPolygon) (i : ℕ) : Option RelativeBoxPolygon :=
  if hi : i < n then code ⟨i, hi⟩ else none

def optionPolygonPerimeter (word : Option RelativeBoxPolygon) : ℕ :=
  word.elim 0 fun p ↦ 2 * p.1 + 4

private theorem occupiedRank_lt_card {V : Type*} [LinearOrder V] (S : Finset V) {a : V} (ha : a ∈ S) :
    occupiedRank S a < S.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  exact (Finset.mem_filter.mp (he.symm ▸ ha)).2.false

private theorem mem_lexBox {S : Finset (SquareLatticeVertex w h)} {v : SquareLatticeVertex w h} :
    toLex v ∈ S.map toLex.toEmbedding ↔ v ∈ S := by simp

private theorem region_not_mem_occupied {S : Finset (SquareLatticeVertex w h)} {C : BoxEmptyComponent S}
    {u : SquareLatticeVertex w h} (hu : u ∈ complementaryRegion C) : u ∉ S := by
  obtain ⟨v, _, rfl⟩ := hu
  exact v.property

private theorem emptyComponent_eq_of_mem_region {S : Finset (SquareLatticeVertex w h)} {C D : BoxEmptyComponent S}
    {u : SquareLatticeVertex w h} (hC : u ∈ complementaryRegion C) (hD : u ∈ complementaryRegion D) : C = D := by
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨y, hy, he⟩ := hD
  have hxy : y = x := Subtype.ext he
  subst y
  exact ConnectedComponent.eq_of_common_vertex hx hy

private theorem coe_componentFinset {S : Finset (SquareLatticeVertex w h)} (C : BoxEmptyComponent S) :
    (complementaryRegionFinset (squareLatticeGraph w h) C : Set (SquareLatticeVertex w h)) = complementaryRegion C := by
  unfold complementaryRegionFinset
  let : Fintype ↥(complementaryRegion C) := Fintype.ofFinite _
  exact Set.coe_toFinset _

/-- The filled outer region and the optional words on the original occupied
sites encode a padded connected support. The nonempty slots count its
bounded complementary components, and record their exact dual perimeter. -/
theorem exists_rankedBoxHoles_with_count
    (S : Finset (SquareLatticeVertex w h)) (hG : (squareLatticeGraph w h).Connected)
    (hS : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (E : BoxEmptyComponent S) (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E)
    (encode : SimpleBoxRegion w h → BoxPolygonCode w h) (hi : Function.Injective encode)
    (hp : ∀ R, boxPerimeter R.val = 2 * (encode R).halfPerimeterExcess + 4)
    (hOrigin : ∀ R, ∃ v ∈ R.val, (∀ u ∈ R.val, toLex v ≤ toLex u) ∧ (encode R).origin = cellLowerCorner v) :
    letI : Fintype (BoxEmptyComponent S) := Fintype.ofFinite _
    letI : DecidableEq (BoxEmptyComponent S) := Classical.decEq _
    ∃ (filled : SimpleBoxRegion w h) (code : Fin S.card → Option RelativeBoxPolygon),
      (filled.val : Set (SquareLatticeVertex w h)) = (complementaryRegion E)ᶜ ∧
      ValidRankedHoles (placeRelativeBoxPolygon encode) (filled.val.map toLex.toEmbedding)
        (S.map toLex.toEmbedding) (extendRankedCode code) ∧
      (∑ i, optionPolygonPerimeter (code i)) =
        (∑ C ∈ Finset.univ.erase E, boxPerimeter (complementaryRegionFinset (squareLatticeGraph w h) C)) ∧
      (Finset.univ.filter (fun i ↦ (code i).isSome = true)).card = (Finset.univ.erase E).card := by
  classical
  let : Fintype (BoxEmptyComponent S) := Fintype.ofFinite _
  let holes := Finset.univ.erase E
  obtain ⟨filled, hFilled⟩ := filled_isSimpleBoxRegion S hG hS E hFrame
  have hh (C : holes) : ∃ H : SimpleBoxRegion w h, (H.val : Set (SquareLatticeVertex w h)) = complementaryRegion C.val :=
    hole_isSimpleBoxRegion S hG hS E C.val hFrame (Finset.mem_erase.mp C.property).1
  choose H hH using hh
  have hhAnchor (C : holes) := holeCode_startsNextTo S E C.val hFrame (Finset.mem_erase.mp C.property).1
    (H C) (hH C) (encode (H C)) (hOrigin (H C))
  choose anchor hAnchor hNext hBefore using hhAnchor
  let A := S.map toLex.toEmbedding
  have hA (C : holes) : toLex (anchor C) ∈ A := mem_lexBox.mpr (hAnchor C)
  have hAnchorInj : Function.Injective anchor := by
    intro C D hEq
    apply Subtype.ext
    obtain ⟨v, hv, _, hCornerC⟩ := hOrigin (H C)
    obtain ⟨u, hu, _, hCornerD⟩ := hOrigin (H D)
    have hSame : (encode (H C)).origin = (encode (H D)).origin := by
      have hc := hNext C
      have hd := hNext D
      unfold BoxPolygonCode.startsNextTo at hc hd
      rw [hEq] at hc
      exact Prod.ext (Fin.ext (hc.1.trans hd.1.symm)) (Fin.ext (hc.2.trans hd.2.symm))
    have hCorners := hCornerC.symm.trans (hSame.trans hCornerD)
    have hCells : v = u := Prod.ext (Fin.ext (congrArg (fun p : DualCorner w h ↦ p.1.val) hCorners))
      (Fin.ext (congrArg (fun p : DualCorner w h ↦ p.2.val) hCorners))
    change v ∈ ((H C).val : Set (SquareLatticeVertex w h)) at hv
    change u ∈ ((H D).val : Set (SquareLatticeVertex w h)) at hu
    rw [hH C] at hv
    rw [hH D, ← hCells] at hu
    exact emptyComponent_eq_of_mem_region hv hu
  let rank (C : holes) : Fin S.card := ⟨occupiedRank A (toLex (anchor C)), by
    rw [← Finset.card_map (s := S) (f := toLex.toEmbedding)]
    exact occupiedRank_lt_card A (hA C)⟩
  have hRankInj : Function.Injective rank := fun C D he ↦ hAnchorInj (toLex.injective
    ((occupiedRank_strictMonoOn A).injOn (hA C) (hA D) (congrArg Fin.val he)))
  let code (i : Fin S.card) : Option RelativeBoxPolygon :=
    if found : ∃ C, rank C = i then some (encode (H found.choose)).relative else none
  have hCode (C : holes) : code (rank C) = some (encode (H C)).relative := by
    have hf : ∃ D, rank D = rank C := ⟨C, rfl⟩
    have hc : hf.choose = C := hRankInj hf.choose_spec
    simp only [code, dite_eq_left hf, hc]
  have hEncode (C : holes) : extendRankedCode code (occupiedRank A (toLex (anchor C))) = some (encode (H C)).relative := by
    unfold extendRankedCode
    rw [dite_eq_left (rank C).isLt]
    exact hCode C
  have hSelect (i : Fin S.card) {word : RelativeBoxPolygon} (he : code i = some word) :
      ∃ C : holes, rank C = i ∧ (encode (H C)).relative = word := by
    classical
    unfold code at he
    split at he
    · next hf => exact ⟨hf.choose, hf.choose_spec, Option.some.inj he⟩
    · contradiction
  let slots : Finset (Fin S.card) := Finset.univ.image rank
  have hNone (i : Fin S.card) (hNo : i ∉ slots) : code i = none := by
    unfold code
    apply dite_eq_right
    exact fun ⟨C, hC⟩ ↦ hNo (hC ▸ Finset.mem_image_of_mem rank (Finset.mem_univ C))
  refine ⟨filled, code, hFilled, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    have haS : ofLex a ∈ S := mem_lexBox.mp ha
    apply mem_lexBox.mpr
    change ofLex a ∈ (filled.val : Set (SquareLatticeVertex w h))
    rw [hFilled]
    exact fun he ↦ region_not_mem_occupied he haS
  · intro a ha word hWord
    have haRank : occupiedRank A a < S.card := by
      rw [← Finset.card_map (s := S) (f := toLex.toEmbedding)]
      exact occupiedRank_lt_card A ha
    rw [extendRankedCode, dite_eq_left haRank] at hWord
    obtain ⟨C, hC, rfl⟩ := hSelect _ hWord
    have hEq : toLex (anchor C) = a :=
      (occupiedRank_strictMonoOn A).injOn (hA C) ha (congrArg Fin.val hC)
    rw [← hEq, placeRelativeBoxPolygon_eq _ hi (H C) _ (hNext C)]
    intro u hu
    have huH : ofLex u ∈ (H C).val := mem_lexBox.mp hu
    have huC : ofLex u ∈ complementaryRegion C.val := hH C ▸ huH
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_lexBox.mpr ?_, fun huS ↦ region_not_mem_occupied huC (mem_lexBox.mp huS)⟩
    change ofLex u ∈ (filled.val : Set (SquareLatticeVertex w h))
    rw [hFilled]
    exact fun huE ↦ (Finset.mem_erase.mp C.property).1 (emptyComponent_eq_of_mem_region huC huE)
  · intro x hx
    have hxF : ofLex x ∈ filled.val := mem_lexBox.mp (Finset.mem_sdiff.mp hx).1
    have hxS : ofLex x ∉ S := fun he ↦ (Finset.mem_sdiff.mp hx).2 (mem_lexBox.mpr he)
    let y : ↥((S : Set (SquareLatticeVertex w h))ᶜ) := ⟨ofLex x, hxS⟩
    let C : BoxEmptyComponent S := _root_.SimpleGraph.connectedComponentMk _ y
    have hxC : ofLex x ∈ complementaryRegion C := ⟨y, rfl, rfl⟩
    have hCE : C ≠ E := by
      intro hEq
      change ofLex x ∈ (filled.val : Set (SquareLatticeVertex w h)) at hxF
      rw [hFilled] at hxF
      exact hxF (hEq ▸ hxC)
    let B : holes := ⟨C, Finset.mem_erase.mpr ⟨hCE, Finset.mem_univ _⟩⟩
    have hxH : ofLex x ∈ (H B).val := by
      change ofLex x ∈ ((H B).val : Set (SquareLatticeVertex w h))
      rw [hH B]
      exact hxC
    refine ⟨toLex (anchor B), hA B, hBefore B (ofLex x) hxH, (encode (H B)).relative, hEncode B, ?_⟩
    rw [placeRelativeBoxPolygon_eq _ hi (H B) _ (hNext B)]
    exact mem_lexBox.mpr hxH
  · calc
      _ = ∑ i ∈ slots, optionPolygonPerimeter (code i) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hNo ↦ by simp [hNone i hNo, optionPolygonPerimeter]
      _ = ∑ C : holes, optionPolygonPerimeter (code (rank C)) :=
        Finset.sum_image (fun _ _ _ _ he ↦ hRankInj he)
      _ = ∑ C : holes, boxPerimeter (H C).val := by
        exact Finset.sum_congr rfl fun C _ ↦ by rw [hCode C, hp]; rfl
      _ = ∑ C ∈ holes.attach, boxPerimeter (complementaryRegionFinset (squareLatticeGraph w h) C.val) := by
        rw [Finset.univ_eq_attach holes]
        exact Finset.sum_congr rfl fun C _ ↦ by
          have he : (H C).val = complementaryRegionFinset (squareLatticeGraph w h) C.val :=
            Finset.coe_injective ((hH C).trans (coe_componentFinset C.val).symm)
          rw [he]
      _ = _ := Finset.sum_attach holes
        (fun C : BoxEmptyComponent S ↦ boxPerimeter (complementaryRegionFinset (squareLatticeGraph w h) C))

  · have hSlots : Finset.univ.filter (fun i ↦ (code i).isSome = true) = slots := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hSome
        by_contra hNo
        simp [hNone i hNo] at hSome
      · intro hi
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hi
        simp [hCode]
    rw [hSlots]
    change (Finset.univ.image rank).card = holes.card
    rw [Finset.card_image_of_injective _ hRankInj, Finset.card_univ, Fintype.card_coe]

/-- The perimeter-only version of the ranked hole encoding. -/
theorem exists_rankedBoxHoles
    (S : Finset (SquareLatticeVertex w h)) (hG : (squareLatticeGraph w h).Connected)
    (hS : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (E : BoxEmptyComponent S) (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E)
    (encode : SimpleBoxRegion w h → BoxPolygonCode w h) (hi : Function.Injective encode)
    (hp : ∀ R, boxPerimeter R.val = 2 * (encode R).halfPerimeterExcess + 4)
    (hOrigin : ∀ R, ∃ v ∈ R.val, (∀ u ∈ R.val, toLex v ≤ toLex u) ∧ (encode R).origin = cellLowerCorner v) :
    letI : Fintype (BoxEmptyComponent S) := Fintype.ofFinite _
    letI : DecidableEq (BoxEmptyComponent S) := Classical.decEq _
    ∃ (filled : SimpleBoxRegion w h) (code : Fin S.card → Option RelativeBoxPolygon),
      (filled.val : Set (SquareLatticeVertex w h)) = (complementaryRegion E)ᶜ ∧
      ValidRankedHoles (placeRelativeBoxPolygon encode) (filled.val.map toLex.toEmbedding)
        (S.map toLex.toEmbedding) (extendRankedCode code) ∧
      ∑ i, optionPolygonPerimeter (code i) =
        ∑ C ∈ Finset.univ.erase E, boxPerimeter (complementaryRegionFinset (squareLatticeGraph w h) C) := by
  obtain ⟨filled, code, hFill, hValid, hPer, _⟩ :=
    exists_rankedBoxHoles_with_count S hG hS E hFrame encode hi hp hOrigin
  exact ⟨filled, code, hFill, hValid, hPer⟩

end PEPSProofs.ReadoutBorn
