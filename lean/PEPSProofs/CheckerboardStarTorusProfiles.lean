import PEPSProofs.CheckerboardStarTorusChild

/-! The local inputs of the finite star witness agree with their torus
values throughout the bounded chart. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- The actual planar selected parents of a remaining site. -/
def starPlanarSelectedAt (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (E.filter fun e ↦ e.1 = p).image Prod.snd

/-- The two planar cut-leg counts of a remaining site. -/
def starPlanarProfile (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (p : ℤ × ℤ) :
    ℕ × ℕ :=
  let selected := starPlanarSelectedAt E p
  (selected.card, ((starPlanarNeighbors p ∩ R) \ selected).card)

private theorem starProfile_box_mono {r s : ℕ} {p : ℤ × ℤ} (h : r ≤ s) (hp : inOffsetBox r p) :
    inOffsetBox s p := by
  have hs : (r : ℤ) ≤ s := by exact_mod_cast h
  exact ⟨hp.1.trans hs, hp.2.trans hs⟩

private theorem starPlanarSelectedAt_box {r : ℕ}
    (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (x : ℤ × ℤ)
    (hE : ∀ e ∈ E, inOffsetBox r e.2) (p : ℤ × ℤ) (hp : p ∈ starPlanarSelectedAt E x) :
    inOffsetBox r p := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  exact hE e (Finset.mem_filter.mp he).1

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

omit [DecidableRel (torusGraph L L).Adj] in
theorem starTorus_selectedAt_transport {r : ℕ} (hL : 2*r < L)
    (root : TorusVertex L L) (turns : Fin 4) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (c : Cut (torusGraph L L)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hE : c.selected = E.image (starTorusEdgeChart root turns))
    (hBox : ∀ e ∈ E, inOffsetBox r e.1) :
    c.selectedAt (starTorusChart root turns x) =
      (starPlanarSelectedAt E x).image (starTorusChart root turns) := by
  rw [Cut.selectedAt,hE,Finset.filter_image,Finset.image_image,starPlanarSelectedAt,Finset.image_image]
  have hFilter : (E.filter fun e ↦ (starTorusEdgeChart root turns e).1 = starTorusChart root turns x) =
      E.filter (fun e ↦ e.1 = x) := by
    apply Finset.filter_congr
    intro e he
    exact ⟨fun heq ↦ starTorusChart_injOn hL root turns (hBox e he) hx heq,
      congrArg (starTorusChart root turns)⟩
  rw [hFilter]
  rfl

theorem starTorus_cutNeighbors_transport {r : ℕ} (hL : 2*(r+1) < L) (root : TorusVertex L L)
    (turns : Fin 4) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (c : Cut (torusGraph L L)) (R : Finset (ℤ × ℤ))
    (hR : c.removed = R.image (starTorusChart root turns)) (hBox : ∀ p ∈ R, inOffsetBox r p) :
    c.cutNeighbors (starTorusChart root turns x) =
      (starPlanarNeighbors x ∩ R).image (starTorusChart root turns) := by
  rw [Cut.cutNeighbors, starTorus_image_neighbors (by omega), hR]
  symm
  apply Finset.image_inter_of_injOn
  have hBound (p : ℤ × ℤ) (hp : p ∈ starPlanarNeighbors x ∪ R) : inOffsetBox (r+1) p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact starPlanarNeighbors_inOffsetBox hx hp
    · exact starProfile_box_mono (by omega) (hBox p hp)
  intro a ha b hb he
  exact starTorusChart_injOn hL root turns
    (hBound a (by simpa only [Finset.mem_union, Set.mem_union, Finset.mem_coe] using ha))
    (hBound b (by simpa only [Finset.mem_union, Set.mem_union, Finset.mem_coe] using hb)) he

/-- Both selected and separately traced leg counts are exactly those read
by the planar finite witness. -/
theorem starTorus_profile_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (c : Cut (torusGraph L L)) (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2) :
    c.profile (starTorusChart root turns x) = starPlanarProfile R E x := by
  let f := starTorusChart root turns
  let S := starPlanarSelectedAt E x
  let N := starPlanarNeighbors x ∩ R
  have hS : c.selectedAt (f x) = S.image f :=
    starTorus_selectedAt_transport (r := r) (by omega) root turns x hx c E hSelected (fun e he ↦ (hE e he).1)
  have hN : c.cutNeighbors (f x) = N.image f :=
    starTorus_cutNeighbors_transport hL root turns x hx c R hRemoved hR
  have hSB (p : ℤ × ℤ) (hp : p ∈ S) : inOffsetBox (r+1) p :=
    starProfile_box_mono (by omega) (starPlanarSelectedAt_box E x (fun e he ↦ (hE e he).2) p hp)
  have hNB (p : ℤ × ℤ) (hp : p ∈ N) : inOffsetBox (r+1) p :=
    starProfile_box_mono (by omega) (hR p (Finset.mem_inter.mp hp).2)
  have hDiff : N.image f \ S.image f = (N \ S).image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpN,hpS⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hpN
      exact Finset.mem_image.mpr ⟨q,Finset.mem_sdiff.mpr
        ⟨hq,fun h ↦ hpS (Finset.mem_image_of_mem _ h)⟩,rfl⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqN,hqS⟩ := Finset.mem_sdiff.mp hq
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hqN,?_⟩
      intro h
      obtain ⟨p,hp,hEq⟩ := Finset.mem_image.mp h
      have he : p = q := starTorusChart_injOn hL root turns (hSB p hp) (hNB q hqN) hEq
      exact hqS (he ▸ hp)
  change ((c.selectedAt (f x)).card, (c.cutNeighbors (f x) \ c.selectedAt (f x)).card) = (S.card,(N \ S).card)
  rw [hS,hN,hDiff, Finset.card_image_of_injOn (fun a ha b hb h ↦
    starTorusChart_injOn hL root turns (hSB a ha) (hSB b hb) h),
    Finset.card_image_of_injOn (fun a ha b hb h ↦
      starTorusChart_injOn hL root turns (hNB a (Finset.mem_sdiff.mp ha).1)
        (hNB b (Finset.mem_sdiff.mp hb).1) h)]

/-- The planar two-step nearness condition used to trim old deletions. -/
def starPlanarNear (x y : ℤ × ℤ) : Prop :=
  x = y ∨ coordinateAdjacent x y ∨ ∃ z, coordinateAdjacent x z ∧ coordinateAdjacent z y

private theorem starPlanar_adj_symm {x y : ℤ × ℤ} (h : coordinateAdjacent x y) :
    coordinateAdjacent y x := by
  rcases x with ⟨x1,x2⟩
  rcases y with ⟨y1,y2⟩
  unfold coordinateAdjacent at h ⊢
  omega

private theorem starPlanar_adj_box {r : ℕ} {x y : ℤ × ℤ} (hx : inOffsetBox r x)
    (h : coordinateAdjacent x y) : inOffsetBox (r+1) y := by
  rcases x with ⟨x1,x2⟩
  rcases y with ⟨y1,y2⟩
  simp only [inOffsetBox, abs_le, Nat.cast_add, Nat.cast_one] at hx ⊢
  dsimp [coordinateAdjacent] at h
  omega

/-- Two-step neighborhood membership agrees with the planar test even
when the intermediate site is in the outer guard. -/
theorem starTorus_starNear_iff {r : ℕ} (hL : 2*r+3 ≤ L) (root : TorusVertex L L) (turns : Fin 4)
    {x y : ℤ × ℤ} (hx : inOffsetBox r x) (hy : inOffsetBox r y) :
    Cut.starNear (torusGraph L L) (starTorusChart root turns x) (starTorusChart root turns y) ↔
      starPlanarNear x y := by
  let f := starTorusChart root turns
  have hAdjXY := starTorusChart_adj_iff hL root turns hx (starProfile_box_mono (by omega) hy)
  change (f x = f y ∨ (torusGraph L L).Adj (f x) (f y) ∨
    ∃ z, (torusGraph L L).Adj (f x) z ∧ (torusGraph L L).Adj z (f y)) ↔ _
  constructor
  · rintro (h | h | ⟨z,hxz,hzy⟩)
    · exact Or.inl (starTorusChart_injOn (by omega) root turns hx hy h)
    · exact Or.inr (Or.inl (hAdjXY.mp h))
    · have hz := ((torusGraph L L).mem_neighborFinset _ _).mpr hxz
      rw [starTorus_image_neighbors (by omega)] at hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      have hwB := starPlanarNeighbors_inOffsetBox hx hw
      exact Or.inr (Or.inr ⟨w,(starTorusChart_adj_iff hL root turns hx hwB).mp hxz,
        starPlanar_adj_symm ((starTorusChart_adj_iff hL root turns hy hwB).mp hzy.symm)⟩)
  · rintro (rfl | h | ⟨z,hxz,hzy⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hAdjXY.mpr h))
    · have hz := starPlanar_adj_box hx hxz
      exact Or.inr (Or.inr ⟨f z,(starTorusChart_adj_iff hL root turns hx hz).mpr hxz,
        ((starTorusChart_adj_iff hL root turns hy hz).mpr (starPlanar_adj_symm hzy)).symm⟩)

/-- The deleted-site trim at an expanded planar star state. -/
noncomputable def starPlanarTrim (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    Finset (ℤ × ℤ) := by
  classical
  exact R.filter (fun y ↦ ∃ e ∈ E, starPlanarNear e.1 y)

/-- The two-neighborhood trim in the torus retains exactly the lifted
deleted sites retained by the planar witness. -/
theorem starTorus_trim_transport {r : ℕ} (hL : 2*r+3 ≤ L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1) :
    c.trimForStar.removed = (starPlanarTrim R E).image (starTorusChart root turns) ∧
      c.trimForStar.selected = E.image (starTorusEdgeChart root turns) := by
  classical
  refine ⟨?_,hSelected⟩
  unfold Cut.trimForStar starPlanarTrim
  dsimp only
  rw [hRemoved, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro y hy
  rw [hSelected]
  constructor
  · rintro ⟨f,hf,hNear⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨e,he,(starTorus_starNear_iff hL root turns (hE e he) (hR y hy)).mp hNear⟩
  · rintro ⟨e,he,hNear⟩
    exact ⟨starTorusEdgeChart root turns e,Finset.mem_image_of_mem _ he,
      (starTorus_starNear_iff hL root turns (hE e he) (hR y hy)).mpr hNear⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar
