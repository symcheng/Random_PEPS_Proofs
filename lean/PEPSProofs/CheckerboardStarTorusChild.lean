import PEPSProofs.CheckerboardStarTorusGeometry

/-! The planar chart preserves legal child choices and their exact
oriented cuts through the bounded star deletion tree. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- The four ordinary planar neighbors of an offset. -/
def starPlanarNeighbors (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 4)).image fun i ↦ x + starSpoke i

/-- A planar cut's available fresh neighbours at the deletion root. -/
def starPlanarFresh (R : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  starPlanarNeighbors x \ R

/-- The oriented edges after a planar matrix or scalar deletion. -/
def starPlanarChildEdges (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (x : ℤ × ℤ)
    (J : Finset (ℤ × ℤ)) (keep : Bool) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (if keep then E.filter (fun e ↦ e.1 ≠ x) else ∅) ∪ J.image fun v ↦ (v,x)

/-- Transport an oriented planar cut edge without reversing its legs. -/
def starTorusEdgeChart {L : ℕ} (root : TorusVertex L L) (turns : Fin 4) (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    TorusVertex L L × TorusVertex L L :=
  (starTorusChart root turns e.1, starTorusChart root turns e.2)

theorem starQuarterTurn_add (turns : Fin 4) (x y : ℤ × ℤ) :
    starQuarterTurn turns (x+y) = starQuarterTurn turns x + starQuarterTurn turns y := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  fin_cases turns <;> simp [starQuarterTurn, add_comm]

theorem starTorusChart_add {L : ℕ} (root : TorusVertex L L) (turns : Fin 4) (x y : ℤ × ℤ) :
    starTorusChart root turns (x+y) =
      torusOffset (starTorusChart root turns x) (starQuarterTurn turns y) := by
  simp only [starTorusChart, starQuarterTurn_add]
  apply Prod.ext <;> simp [torusOffset, Int.cast_add, add_assoc]

private theorem starChild_box_mono {r s : ℕ} {p : ℤ × ℤ} (h : r ≤ s) (hp : inOffsetBox r p) :
    inOffsetBox s p := by
  have hs : (r : ℤ) ≤ s := by exact_mod_cast h
  exact ⟨hp.1.trans hs, hp.2.trans hs⟩

theorem starPlanarNeighbors_inOffsetBox {r : ℕ} {x y : ℤ × ℤ} (hx : inOffsetBox r x)
    (hy : y ∈ starPlanarNeighbors x) : inOffsetBox (r+1) y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  have h := starSpoke_inOffsetBox i
  exact ⟨by simpa using (abs_add_le x.1 (starSpoke i).1).trans (add_le_add hx.1 h.1),
    by simpa using (abs_add_le x.2 (starSpoke i).2).trans (add_le_add hx.2 h.2)⟩

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

theorem starTorus_image_neighbors (hL : 3 ≤ L) (root : TorusVertex L L) (turns : Fin 4) (x : ℤ × ℤ) :
    (torusGraph L L).neighborFinset (starTorusChart root turns x) =
      (starPlanarNeighbors x).image (starTorusChart root turns) := by
  rw [starTorus_neighborFinset hL, starPlanarNeighbors, Finset.image_image]
  have hRotate : Function.Injective (fun i : Fin 4 ↦ turns + i) := fun _ _ h ↦ add_left_cancel h
  have hUniv : (Finset.univ : Finset (Fin 4)).image (fun i ↦ turns+i) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hRotate]
  conv_lhs => rw [← hUniv, Finset.image_image]
  simp only [Function.comp_def, starTorusChart_add, starQuarterTurn_spoke]

/-- The ambient torus introduces no additional fresh choices in the
one-site guard of a bounded coordinate cut. -/
theorem starTorus_fresh_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (c : Cut (torusGraph L L)) (R : Finset (ℤ × ℤ))
    (hR : c.removed = R.image (starTorusChart root turns))
    (hBox : ∀ p ∈ R, inOffsetBox r p) :
    c.freshNeighbors (starTorusChart root turns x) =
      (starPlanarFresh R x).image (starTorusChart root turns) := by
  rw [Cut.freshNeighbors, starTorus_image_neighbors (by omega), hR]
  ext v
  constructor
  · intro h
    obtain ⟨hyImage,hR'⟩ := Finset.mem_sdiff.mp h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hyImage
    refine Finset.mem_image.mpr ⟨y,Finset.mem_sdiff.mpr ⟨hy,?_⟩,rfl⟩
    exact fun hm ↦ hR' (Finset.mem_image_of_mem _ hm)
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hyR⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hy,?_⟩
    intro h
    obtain ⟨z,hz,hEq⟩ := Finset.mem_image.mp h
    have he : z = y := starTorusChart_injOn hL root turns (starChild_box_mono (by omega) (hBox z hz))
      (starPlanarNeighbors_inOffsetBox hx hy) hEq
    exact hyR (he ▸ hz)

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
/-- A selected-edge filter compares the same remaining endpoints before
and after reduction modulo the period. -/
theorem starTorus_filter_selected {r : ℕ} (hL : 2*r < L) (root : TorusVertex L L) (turns : Fin 4)
    (x : ℤ × ℤ) (hx : inOffsetBox r x) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hE : ∀ e ∈ E, inOffsetBox r e.1) :
    (E.image (starTorusEdgeChart root turns)).filter (fun e ↦ e.1 ≠ starTorusChart root turns x) =
      (E.filter fun e ↦ e.1 ≠ x).image (starTorusEdgeChart root turns) := by
  rw [Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro e he
  exact not_congr ⟨fun h ↦ starTorusChart_injOn hL root turns (hE e he) hx h,
    congrArg (starTorusChart root turns)⟩

/-- A torus child choice is exactly a planar fresh subset. Both matrix
and scalar children transport the deleted sites and oriented selected
edges, and the required coordinate box grows by only one unit. -/
theorem starTorus_child_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (c : Cut (torusGraph L L)) (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (J : Finset (TorusVertex L L)) (hJ : J ⊆ c.freshNeighbors (starTorusChart root turns x))
    (keep : Bool) :
    ∃ K ⊆ starPlanarFresh R x, K.image (starTorusChart root turns) = J ∧ K.card = J.card ∧
      let child := c.eraseRoot (starTorusChart root turns x) J hJ keep
      child.removed = (insert x R).image (starTorusChart root turns) ∧
      child.selected = (starPlanarChildEdges E x K keep).image (starTorusEdgeChart root turns) ∧
      (∀ p ∈ insert x R, inOffsetBox (r+1) p) ∧
      ∀ e ∈ starPlanarChildEdges E x K keep, inOffsetBox (r+1) e.1 ∧ inOffsetBox (r+1) e.2 := by
  have hFresh := starTorus_fresh_transport hL root turns x hx c R hRemoved hR
  have hSub : J ⊆ (starPlanarFresh R x).image (starTorusChart root turns) := hFresh ▸ hJ
  obtain ⟨K,hK,hImage⟩ := Finset.subset_image_iff.mp hSub
  have hBoxK (q : ℤ × ℤ) (hq : q ∈ K) : inOffsetBox (r+1) q :=
    starPlanarNeighbors_inOffsetBox hx (Finset.mem_sdiff.mp (hK hq)).1
  have hCard : K.card = J.card := by
    rw [← hImage, Finset.card_image_of_injOn (fun a ha b hb h ↦
      starTorusChart_injOn hL root turns (hBoxK a ha) (hBoxK b hb) h)]
  have hFilter := starTorus_filter_selected (r := r) (by omega) root turns x hx E fun e he ↦ (hE e he).1
  refine ⟨K,hK,hImage,hCard,?_,?_,?_,?_⟩
  · simp only [Cut.eraseRoot, Finset.image_insert, hRemoved]
  · simp only [Cut.eraseRoot, starPlanarChildEdges, Finset.image_union]
    have hNew : J.image (fun v ↦ (v,starTorusChart root turns x)) =
        (K.image (fun v ↦ (v,x))).image (starTorusEdgeChart root turns) := by
      rw [← hImage, Finset.image_image, Finset.image_image]
      rfl
    rw [hSelected,hNew,hFilter]
    cases keep <;> simp
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact starChild_box_mono (by omega) hx
    · exact starChild_box_mono (by omega) (hR p hp)
  · intro e he
    rcases Finset.mem_union.mp he with hOld | hNew
    · have h : e ∈ E := by cases keep <;> simp_all
      exact ⟨starChild_box_mono (by omega) (hE e h).1,starChild_box_mono (by omega) (hE e h).2⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hNew
      exact ⟨hBoxK v hv, starChild_box_mono (by omega) hx⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar
