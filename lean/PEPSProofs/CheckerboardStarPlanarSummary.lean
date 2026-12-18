import PEPSProofs.CheckerboardStarPlanarCheck

/-! The finite star checker can store a frontier as a multiset of
surviving endpoints, with one occurrence per selected leg. The summary
keeps the deleted vertices so the separate trace counts can be recovered. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

abbrev StarPoint := ℤ × ℤ

structure PlanarCutSummary where
  removed : Finset StarPoint
  selectedLegs : Multiset StarPoint

instance : DecidableEq PlanarCutSummary := fun a b ↦
  decidable_of_iff (a.removed = b.removed ∧ a.selectedLegs = b.selectedLegs) (by
    cases a
    cases b
    simp only [PlanarCutSummary.mk.injEq])

namespace PlanarCutSummary

def ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint)) : PlanarCutSummary :=
  ⟨R, E.val.map Prod.fst⟩

def endpoints (s : PlanarCutSummary) : Finset StarPoint := s.selectedLegs.toFinset

def profile (s : PlanarCutSummary) (p : StarPoint) : ℕ × ℕ :=
  let o := s.selectedLegs.count p
  (o, (starPlanarNeighbors p ∩ s.removed).card - o)

def fresh (s : PlanarCutSummary) (x : StarPoint) : Finset StarPoint := starPlanarFresh s.removed x

def trim (s : PlanarCutSummary) : PlanarCutSummary :=
  {s with removed := s.removed.filter fun y ↦ ∃ x ∈ s.endpoints, starPlanarNearSearch x y}

def eraseRoot (s : PlanarCutSummary) (x : StarPoint) (J : Finset StarPoint) (keep : Bool) :
    PlanarCutSummary :=
  ⟨insert x s.removed, (if keep then s.selectedLegs.filter (· ≠ x) else 0) + J.val⟩

@[simp] theorem endpoints_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint)) :
    (ofEdges R E).endpoints = E.image Prod.fst := by
  ext x
  simp [endpoints, ofEdges, Finset.mem_image, Multiset.mem_map]

theorem count_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint)) (x : StarPoint) :
    (ofEdges R E).selectedLegs.count x = (starPlanarSelectedAt E x).card := by
  have hi : Set.InjOn (@Prod.snd StarPoint StarPoint) ↑(E.filter fun e ↦ e.1 = x) := by
    intro a ha b hb hab
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
  rw [starPlanarSelectedAt, Finset.card_image_of_injOn hi]
  simp only [ofEdges, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    Function.comp_def, Finset.card]
  congr 1
  simp only [Finset.filter_val, eq_comm (a := x)]

/-- If the oriented edges are legal for the planar deleted set, their
second coordinate identifies a subset of the deleted neighbors. -/
theorem profile_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint)) (x : StarPoint)
    (hE : ∀ e ∈ E, e.2 ∈ starPlanarNeighbors e.1 ∧ e.2 ∈ R) :
    (ofEdges R E).profile x = starPlanarProfile R E x := by
  have hs : starPlanarSelectedAt E x ⊆ starPlanarNeighbors x ∩ R := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨heE, hex⟩ := Finset.mem_filter.mp he
    simpa only [hex, Finset.mem_inter] using hE e heE
  have hc : (E.val.map Prod.fst).count x = (starPlanarSelectedAt E x).card := count_ofEdges R E x
  simp only [profile, starPlanarProfile, Finset.card_sdiff_of_subset hs, ofEdges, hc]

theorem trim_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint)) :
    (ofEdges R E).trim = ofEdges (starPlanarTrim R E) E := by
  unfold trim
  rw [endpoints_ofEdges, ← starPlanarTrimSearch_eq]
  congr 1
  ext y
  simp only [starPlanarTrimSearch, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hy, x, ⟨e, he, rfl⟩, hn⟩
    exact ⟨hy, e, he, hn⟩
  · rintro ⟨hy, e, he, hn⟩
    exact ⟨hy, e.1, ⟨e, he, rfl⟩, hn⟩

theorem eraseRoot_ofEdges (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (x : StarPoint) (J : Finset StarPoint) (keep : Bool) (hx : ∀ e ∈ E, e.2 ≠ x) :
    (ofEdges R E).eraseRoot x J keep = ofEdges (insert x R) (starPlanarChildEdges E x J keep) := by
  let A := if keep then E.filter (fun e ↦ e.1 ≠ x) else ∅
  let B := J.image fun y ↦ (y, x)
  have hAB : Disjoint A.val B.val := by
    refine Multiset.disjoint_left.mpr fun {e} heA heB ↦ ?_
    have heE : e ∈ E := by
      change e ∈ A at heA
      cases keep <;> simp [A] at heA
      exact heA.1
    change e ∈ B at heB
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp heB
    exact hx _ heE rfl
  have hNew : B.val.map Prod.fst = J.val := by
    have hi : Function.Injective (fun y : StarPoint ↦ (y, x)) := fun _ _ h ↦ congrArg Prod.fst h
    dsimp only [B]
    rw [Finset.image_val_of_injOn hi.injOn, Multiset.map_map]
    exact Multiset.map_id _
  have hOld : A.val.map Prod.fst = if keep then (E.val.map Prod.fst).filter (· ≠ x) else 0 := by
    cases keep
    · simp [A]
    · simp only [A, ite_true, Finset.filter_val, Multiset.filter_map, Function.comp_def]
  change PlanarCutSummary.mk (insert x R) _ = PlanarCutSummary.mk (insert x R) ((A ∪ B).val.map Prod.fst)
  rw [Finset.union_val, ← Multiset.add_eq_union_iff_disjoint.mpr hAB, Multiset.map_add, hOld, hNew]
  rfl

end PlanarCutSummary

end PEPSProofs.ReadoutBorn.CheckerboardStar
