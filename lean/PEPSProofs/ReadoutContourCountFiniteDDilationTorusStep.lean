import PEPSProofs.ReadoutContourCountFiniteDDilationStep
import PEPSProofs.ReadoutContourCountPeeling

/-! Adding a torus site with one chosen predecessor increases the
closed-neighborhood perimeter by at most two. With two predecessors
it cannot increase. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj torusHorizontalNeighbor torusVerticalNeighbor)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

local notation "Γ" => torusGraph L L

private def sharesAxis (x a b : TorusVertex L L) : Prop := (a.1 = x.1 ↔ b.1 = x.1)

private theorem horizontal_of_x_ne {x a : TorusVertex L L} (h : (Γ).Adj x a) (ha : a.1 ≠ x.1) :
    torusHorizontalNeighbor x a :=
  (torusGraph_adj x a).mp h |>.resolve_right (fun hv ↦ ha hv.1.symm)

private theorem vertical_of_x_eq {x b : TorusVertex L L} (h : (Γ).Adj x b) (hb : b.1 = x.1) :
    torusVerticalNeighbor x b := by
  apply ((torusGraph_adj x b).mp h).resolve_left
  rintro ⟨_, he | he⟩
  · rw [hb] at he
    exact (one_ne_zero (α := ZMod L)) (add_eq_left.mp he)
  · rw [hb] at he
    exact (one_ne_zero (α := ZMod L)) (add_eq_left.mp he)

private theorem exists_horizontal_vertical_corner {x a b : TorusVertex L L} (ha : a.1 ≠ x.1) (hb : b.1 = x.1)
    (ea : (Γ).Adj x a) (eb : (Γ).Adj x b) : ∃ d, d ≠ x ∧ (Γ).Adj a d ∧ (Γ).Adj b d := by
  obtain ⟨hay, hax⟩ := horizontal_of_x_ne ea ha
  obtain ⟨_, hby⟩ := vertical_of_x_eq eb hb
  let d : TorusVertex L L := (a.1, b.2)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro he
    have hx : d.1 = x.1 := congrArg (fun p : TorusVertex L L ↦ p.1) he
    exact ha hx
  · apply (torusGraph_adj _ _).mpr
    exact Or.inr ⟨rfl, hay ▸ hby⟩
  · apply (torusGraph_adj _ _).mpr
    exact Or.inl ⟨rfl, hb.symm ▸ hax⟩

private theorem exists_perpendicular_corner {x a b : TorusVertex L L} (ha : (Γ).Adj x a) (hb : (Γ).Adj x b)
    (hPerp : ¬ sharesAxis x a b) : ∃ d, d ≠ x ∧ (Γ).Adj a d ∧ (Γ).Adj b d := by
  by_cases hax : a.1 = x.1
  · have hbx : b.1 ≠ x.1 := by simpa [sharesAxis, hax] using hPerp
    obtain ⟨d, hd, hbd, had⟩ := exists_horizontal_vertical_corner hbx hax hb ha
    exact ⟨d, hd, had, hbd⟩
  · have hbx : b.1 = x.1 := by simpa [sharesAxis, hax] using hPerp
    exact exists_horizontal_vertical_corner hax hbx ha hb

private noncomputable def axisNeighbors (x a : TorusVertex L L) : Finset (TorusVertex L L) := by
  classical
  exact ((Γ).neighborFinset x).filter (sharesAxis x a)

private theorem mem_axisNeighbors {x a b : TorusVertex L L} :
    b ∈ axisNeighbors x a ↔ (Γ).Adj x b ∧ sharesAxis x a b := by
  classical
  simp [axisNeighbors]

private theorem axisNeighbors_card_le_two (x a : TorusVertex L L) : (axisNeighbors x a).card ≤ 2 := by
  classical
  by_cases ha : a.1 = x.1
  · let T : Finset (TorusVertex L L) := {(x.1, x.2 + 1), (x.1, x.2 - 1)}
    have hSub : axisNeighbors x a ⊆ T := by
      intro b hb
      obtain ⟨he, hAxis⟩ := mem_axisNeighbors.mp hb
      have hbx : b.1 = x.1 := hAxis.mp ha
      obtain ⟨_, hv | hv⟩ := vertical_of_x_eq he hbx
      · have hEq : b = (x.1, x.2 + 1) := Prod.ext hbx hv.symm
        simp [T, hEq]
      · have hEq : b = (x.1, x.2 - 1) := Prod.ext hbx (eq_sub_of_add_eq hv)
        simp [T, hEq]
    exact (Finset.card_le_card hSub).trans Finset.card_le_two
  · let T : Finset (TorusVertex L L) := {(x.1 + 1, x.2), (x.1 - 1, x.2)}
    have hSub : axisNeighbors x a ⊆ T := by
      intro b hb
      obtain ⟨he, hAxis⟩ := mem_axisNeighbors.mp hb
      have hbx : b.1 ≠ x.1 := fun h ↦ ha (hAxis.mpr h)
      obtain ⟨hy, hx | hx⟩ := horizontal_of_x_ne he hbx
      · have hEq : b = (x.1 + 1, x.2) := Prod.ext hx.symm hy.symm
        simp [T, hEq]
      · have hEq : b = (x.1 - 1, x.2) := Prod.ext (eq_sub_of_add_eq hx) hy.symm
        simp [T, hEq]
    exact (Finset.card_le_card hSub).trans Finset.card_le_two

private theorem torus_contact_count_ge_two (S : Finset (TorusVertex L L)) {x u y : TorusVertex L L}
    (hx : x ∈ closedSupportNeighborhood Γ S) (hu : u ∈ S) (huAdj : (Γ).Adj x u) (hyAdj : (Γ).Adj x y)
    (hPerp : ¬ sharesAxis x u y) : 2 ≤ ((Γ).neighborFinset y ∩ closedSupportNeighborhood Γ S).card := by
  obtain ⟨d, hd, hdu, hdy⟩ := exists_perpendicular_corner huAdj hyAdj hPerp
  exact Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨((Γ).mem_neighborFinset _ _).mpr hyAdj.symm, hx⟩,
    d, Finset.mem_inter.mpr ⟨((Γ).mem_neighborFinset _ _).mpr hdy,
      (mem_closedSupportNeighborhood_iff Γ).mpr (Or.inr ⟨u, hu, hdu⟩)⟩, hd.symm⟩

/-- In the new ring, only one site can have a single contact with the
old closed neighbourhood. Two predecessors rule this out entirely. -/
theorem torus_closedNeighborhood_contacts (J : SimpleGraph (TorusVertex L L)) [DecidableRel J.Adj]
    (hJ : J ≤ Γ) (S : Finset (TorusVertex L L)) (x : TorusVertex L L)
    (hOne : 0 < supportDegree J S x) :
    let R := closedSupportNeighborhood Γ S
    let T := (Γ).neighborFinset x \ R
    x ∈ R ∧ ∃ bad ⊆ T, bad.card ≤ (if supportDegree J S x = 1 then 1 else 0) ∧
      ∀ y ∈ T, 2 ≤ ((Γ).neighborFinset y ∩ R).card + if y ∈ bad then 1 else 0 := by
  classical
  let P := S.filter (J.Adj x)
  let R := closedSupportNeighborhood Γ S
  let T := (Γ).neighborFinset x \ R
  let inc (y : TorusVertex L L) := ((Γ).neighborFinset y ∩ R).card
  let bad := T.filter (fun y ↦ ∀ u ∈ P, sharesAxis x u y)
  have hx : x ∈ R := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hOne
    exact (mem_closedSupportNeighborhood_iff Γ).mpr (Or.inr ⟨u, (Finset.mem_filter.mp hu).1, (hJ (Finset.mem_filter.mp hu).2).symm⟩)
  have hAdjT {y : TorusVertex L L} (hy : y ∈ T) : (Γ).Adj x y :=
    ((Γ).mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hy).1
  have hPred {u : TorusVertex L L} (hu : u ∈ P) : u ∈ R ∧ (Γ).Adj x u :=
    ⟨(mem_closedSupportNeighborhood_iff Γ).mpr (Or.inl (Finset.mem_filter.mp hu).1), hJ (Finset.mem_filter.mp hu).2⟩
  have hBadCard : bad.card ≤ if supportDegree J S x = 1 then 1 else 0 := by
    split
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp hOne
      have huN : u ∈ axisNeighbors x u := mem_axisNeighbors.mpr ⟨(hPred hu).2, Iff.rfl⟩
      have hSub : bad ⊆ (axisNeighbors x u).erase u := by
        intro y hy
        obtain ⟨hyT, hyAxis⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨?_, mem_axisNeighbors.mpr ⟨hAdjT hyT, hyAxis u hu⟩⟩
        exact fun he ↦ (Finset.mem_sdiff.mp hyT).2 (he.symm ▸ (hPred hu).1)
      exact (Finset.card_le_card hSub).trans (by
        rw [Finset.card_erase_of_mem huN]
        have h := axisNeighbors_card_le_two x u
        omega)
    · rename_i hNotOne
      have hSize : 1 < P.card := by change 1 < supportDegree J S x; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hSize
      apply Nat.le_of_eq
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyT, hyAxis⟩ := Finset.mem_filter.mp hy
      have hny := (Finset.mem_sdiff.mp hyT).2
      have huy : u ≠ y := fun he ↦ hny (he ▸ (hPred hu).1)
      have hvy : v ≠ y := fun he ↦ hny (he ▸ (hPred hv).1)
      have hSub : ({u, v, y} : Finset (TorusVertex L L)) ⊆ axisNeighbors x y := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hu' | hv' | hy'
        · subst a
          exact mem_axisNeighbors.mpr ⟨(hPred hu).2, (hyAxis u hu).symm⟩
        · subst a
          exact mem_axisNeighbors.mpr ⟨(hPred hv).2, (hyAxis v hv).symm⟩
        · subst a
          exact mem_axisNeighbors.mpr ⟨hAdjT hyT, Iff.rfl⟩
      have hLE := (Finset.card_le_card hSub).trans (axisNeighbors_card_le_two x y)
      simp [huv, huy, hvy] at hLE
  have hBenefit (y : TorusVertex L L) (hy : y ∈ T) : 2 ≤ inc y + if y ∈ bad then 1 else 0 := by
    by_cases hY : y ∈ bad
    · have hPos : 0 < inc y := Finset.card_pos.mpr
        ⟨x, Finset.mem_inter.mpr ⟨((Γ).mem_neighborFinset _ _).mpr (hAdjT hy).symm, hx⟩⟩
      simp only [hY, ite_true]
      omega
    · have hNot : ∃ u ∈ P, ¬ sharesAxis x u y := by
        by_contra! h
        exact hY (Finset.mem_filter.mpr ⟨hy, h⟩)
      obtain ⟨u, hu, hAxis⟩ := hNot
      simp only [hY, ite_false, Nat.add_zero]
      exact torus_contact_count_ge_two S hx (Finset.mem_filter.mp hu).1 (hPred hu).2 (hAdjT hy) hAxis
  exact ⟨hx, bad, Finset.filter_subset _ _, hBadCard, hBenefit⟩

variable [Fact (2 < L)]

/-- A non-leaf centre has a side neighbour c such that y and c
share a second corner in the final closed neighbourhood. -/
theorem torus_side_corner (S : Finset (TorusVertex L L)) {x y : TorusVertex L L}
    (hy : (Γ).Adj x y) (hx : 1 < supportDegree Γ S x) :
    ∃ c z, (Γ).Adj x c ∧ c ≠ y ∧ z ≠ x ∧ (Γ).Adj y z ∧ (Γ).Adj c z ∧
      z ∈ closedSupportNeighborhood Γ S := by
  classical
  have pick : ∃ c, (Γ).Adj x c ∧ ¬ sharesAxis x y c ∧ (y ∈ S ∨ c ∈ S) := by
    by_contra! hn
    have lim := axisNeighbors_card_le_two x y
    by_cases h : y ∈ S
    · have sub : (Γ).neighborFinset x ⊆ axisNeighbors x y := by
        intro c hc
        have e := ((Γ).mem_neighborFinset _ _).mp hc
        exact mem_axisNeighbors.mpr ⟨e, by_contra fun ht ↦ (hn c e ht).1 h⟩
      have b := (Finset.card_le_card sub).trans lim
      have degree : ((Γ).neighborFinset x).card = 4 := torus_degree_four x
      omega
    · let P := S.filter ((Γ).Adj x)
      have sub : insert y P ⊆ axisNeighbors x y := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hi
        · exact mem_axisNeighbors.mpr ⟨hy, Iff.rfl⟩
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp hi
        exact mem_axisNeighbors.mpr ⟨he, by_contra fun ht ↦ (hn c he ht).2 hs⟩
      have b := (Finset.card_le_card sub).trans lim
      rw [Finset.card_insert_of_notMem (by simp [P, h])] at b
      change 1 < P.card at hx
      omega
  obtain ⟨c, hc, hp, hs⟩ := pick
  obtain ⟨z, hz, hyz, hcz⟩ := exists_perpendicular_corner hy hc hp
  refine ⟨c, z, hc, ?_, hz, hyz, hcz, (mem_closedSupportNeighborhood_iff Γ).mpr (.inr ?_)⟩
  · exact fun he ↦ hp (he ▸ Iff.rfl)
  rcases hs with h | h
  · exact ⟨y, h, hyz⟩
  · exact ⟨c, h, hcz⟩

/-- The increment bound uses predecessors of a subgraph of the actual
torus, so it also applies along the order coming from a planar lift. -/
theorem torus_closedNeighborhood_perimeter_insert_le (J : SimpleGraph (TorusVertex L L)) [DecidableRel J.Adj]
    (hJ : J ≤ Γ) (S : Finset (TorusVertex L L)) (x : TorusVertex L L)
    (hOne : 0 < supportDegree J S x) (_hTwo : supportDegree J S x ≤ 2) :
    supportBoundaryCount Γ (closedSupportNeighborhood Γ (insert x S)) ≤
      supportBoundaryCount Γ (closedSupportNeighborhood Γ S) + 2 * (if supportDegree J S x = 1 then 1 else 0) := by
  classical
  let R := closedSupportNeighborhood Γ S
  let T := (Γ).neighborFinset x \ R
  let inc (y : TorusVertex L L) := ((Γ).neighborFinset y ∩ R).card
  obtain ⟨hx, bad, hSub, hBadCard, hBenefit⟩ :=
    torus_closedNeighborhood_contacts J hJ S x hOne
  have hRT : Disjoint R T := Finset.disjoint_left.mpr fun _ huR huT ↦ (Finset.mem_sdiff.mp huT).2 huR
  have hSumBad : (∑ y ∈ T, if y ∈ bad then (1 : ℕ) else 0) = bad.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset hSub, Nat.cast_id]
  have hSum : 2 * T.card ≤ (∑ y ∈ T, inc y) + bad.card := by
    have h := Finset.sum_le_sum (s := T) hBenefit
    rw [Finset.sum_add_distrib, hSumBad] at h
    simpa [Nat.mul_comm] using h
  have hUnion : supportBoundaryCount Γ (R ∪ T) + 2 * ∑ y ∈ T, inc y ≤ supportBoundaryCount Γ R + 4 * T.card :=
    supportBoundaryCount_union_add_contacts_le Γ R T hRT torus_degree_four
  rw [closedSupportNeighborhood_insert Γ S hx]
  change supportBoundaryCount Γ (R ∪ T) ≤ supportBoundaryCount Γ R + _
  omega

end PEPSProofs.ReadoutBorn
