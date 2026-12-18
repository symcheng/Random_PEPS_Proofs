import PEPSProofs.CheckerboardStarGeometry
import PEPSProofs.CheckerboardStarTariffs
import PEPSProofs.TorusGuardBox

/-! The star types of the planar checkerboard certificate are exactly the
isolated proper torus stars. Selected edges point from the remaining
endpoint to their common deleted center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- The four axial displacements, listed counterclockwise. -/
def starSpoke (i : Fin 4) : ℤ × ℤ := ![(1,0),(0,1),(-1,0),(0,-1)] i

/-- Counterclockwise rotation through a multiple of a quarter turn. -/
def starQuarterTurn (turns : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  ![p,(-p.2,p.1),(-p.1,-p.2),(p.2,-p.1)] turns

/-- One, opposite pair, adjacent pair, and three spokes, in tariff order. -/
def starRepresentative (shape : Fin 4) : Finset (Fin 4) :=
  ![{0},{0,2},{0,1},{0,1,2}] shape

/-- The exact oriented planar edges used by the four representative stars. -/
def starRepresentativeEdges (shape : Fin 4) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (starRepresentative shape).image fun i ↦ (starSpoke i, 0)

@[simp] theorem starQuarterTurn_zero (turns : Fin 4) : starQuarterTurn turns 0 = 0 := by
  fin_cases turns <;> decide +kernel

theorem starQuarterTurn_spoke (turns i : Fin 4) :
    starQuarterTurn turns (starSpoke i) = starSpoke (turns + i) := by
  fin_cases turns <;> fin_cases i <;> decide +kernel

theorem starQuarterTurn_injective (turns : Fin 4) : Function.Injective (starQuarterTurn turns) := by
  intro p q h
  rcases p with ⟨px,py⟩
  rcases q with ⟨qx,qy⟩
  fin_cases turns <;> simp [starQuarterTurn] at h ⊢ <;> omega

theorem starQuarterTurn_coordinateAdjacent (turns : Fin 4) (p q : ℤ × ℤ) :
    coordinateAdjacent (starQuarterTurn turns p) (starQuarterTurn turns q) ↔ coordinateAdjacent p q := by
  rcases p with ⟨px,py⟩
  rcases q with ⟨qx,qy⟩
  fin_cases turns <;> simp [starQuarterTurn, coordinateAdjacent] <;> omega

theorem starQuarterTurn_inOffsetBox (turns : Fin 4) (r : ℕ) (p : ℤ × ℤ) :
    inOffsetBox r (starQuarterTurn turns p) ↔ inOffsetBox r p := by
  rcases p with ⟨x,y⟩
  fin_cases turns <;> simp [starQuarterTurn, inOffsetBox, and_comm]

theorem starSpoke_inOffsetBox (i : Fin 4) : inOffsetBox 1 (starSpoke i) := by
  fin_cases i <;> unfold inOffsetBox <;> decide +kernel

theorem starSpoke_injective : Function.Injective starSpoke := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem starRepresentative_card (shape : Fin 4) : (starRepresentative shape).card = starArity shape := by
  fin_cases shape <;> decide +kernel

theorem starRepresentativeEdges_card (shape : Fin 4) : (starRepresentativeEdges shape).card = starArity shape := by
  fin_cases shape <;> decide +kernel

/-- Every nonempty proper subset of four axial directions is a rotation
of the representative of its shape. -/
theorem starSpokes_classify (J : Finset (Fin 4)) (hJ : J.Nonempty) (hCard : J.card ≤ 3) :
    ∃ shape turns : Fin 4, J = (starRepresentative shape).image (fun i ↦ turns+i) := by
  have check : ∀ J : Finset (Fin 4), J.Nonempty → J.card ≤ 3 →
      ∃ shape turns : Fin 4, J = (starRepresentative shape).image (fun i ↦ turns+i) := by
    decide +kernel
  exact check J hJ hCard

/-- The chart placing a rotated planar star at a torus center. -/
def starTorusChart {L : ℕ} (root : TorusVertex L L) (turns : Fin 4) (p : ℤ × ℤ) : TorusVertex L L :=
  torusOffset root (starQuarterTurn turns p)

@[simp] theorem starTorusChart_zero {L : ℕ} (root : TorusVertex L L) (turns : Fin 4) :
    starTorusChart root turns 0 = root := by
  rw [starTorusChart, starQuarterTurn_zero]
  apply Prod.ext <;> simp [torusOffset]

theorem starTorusChart_injOn {L r : ℕ} (hL : 2*r < L) (root : TorusVertex L L) (turns : Fin 4) :
    Set.InjOn (starTorusChart root turns) {p | inOffsetBox r p} := by
  intro p hp q hq he
  exact starQuarterTurn_injective turns
    (torusOffset_inj_of_inBox hL root ((starQuarterTurn_inOffsetBox turns r p).mpr hp)
      ((starQuarterTurn_inOffsetBox turns r q).mpr hq) he)

theorem starTorusChart_adj_iff {L r : ℕ} [NeZero L] [Fact (1 < L)]
    (hL : 2*r+3 ≤ L) (root : TorusVertex L L) (turns : Fin 4) {p q : ℤ × ℤ}
    (hp : inOffsetBox r p) (hq : inOffsetBox (r+1) q) :
    (torusGraph L L).Adj (starTorusChart root turns p) (starTorusChart root turns q) ↔
      coordinateAdjacent p q :=
  (torusOffset_adj_iff hL root ((starQuarterTurn_inOffsetBox turns r p).mpr hp)
    ((starQuarterTurn_inOffsetBox turns (r+1) q).mpr hq)).trans
      (starQuarterTurn_coordinateAdjacent turns p q)

private theorem starSpoke_axis_classify (p : ℤ × ℤ) :
    coordinateAdjacent (0 : ℤ × ℤ) p ↔ ∃ i : Fin 4, starSpoke i = p := by
  constructor
  · rcases p with ⟨x,y⟩
    rintro (⟨hy,hx | hx⟩ | ⟨hx,hy | hy⟩)
    · exact ⟨0, Prod.ext (by change 1 = x; simpa using hx) (by exact hy)⟩
    · exact ⟨2, Prod.ext (by change -1 = x; change x + 1 = 0 at hx; omega) (by exact hy)⟩
    · exact ⟨1, Prod.ext (by exact hx) (by change 1 = y; simpa using hy)⟩
    · exact ⟨3, Prod.ext (by exact hx) (by change -1 = y; change y + 1 = 0 at hy; omega)⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> unfold coordinateAdjacent <;> decide +kernel

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- All torus neighbors of a center are exactly the images of the four
axial displacements, even at a seam. -/
theorem starTorus_neighborFinset (hL : 3 ≤ L) (root : TorusVertex L L) :
    (torusGraph L L).neighborFinset root =
      (Finset.univ : Finset (Fin 4)).image (fun i ↦ torusOffset root (starSpoke i)) := by
  have hZero : inOffsetBox 0 (0 : ℤ × ℤ) := by simp [inOffsetBox]
  have hz : torusOffset root 0 = root := by
    apply Prod.ext <;> simp [torusOffset]
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    obtain ⟨p,hp,hEq⟩ := torusOffset_adj_into_guard root hZero (by simpa only [hz] using h)
    have h' : coordinateAdjacent (0 : ℤ × ℤ) p :=
      (torusOffset_adj_iff (r := 0) hL root hZero hp).mp (by simpa only [hz,hEq] using h)
    obtain ⟨i,rfl⟩ := (starSpoke_axis_classify p).mp h'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩
  · rintro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have hi := (starSpoke_axis_classify (starSpoke i)).mpr ⟨i,rfl⟩
    simpa only [hz] using (torusOffset_adj_iff (r := 0) hL root hZero (starSpoke_inOffsetBox i)).mpr hi

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_spoke_injective (hL : 3 ≤ L) (root : TorusVertex L L) :
    Function.Injective (fun i ↦ torusOffset root (starSpoke i)) := by
  intro i j h
  exact starSpoke_injective (torusOffset_inj_of_inBox (r := 1) (by omega) root
    (starSpoke_inOffsetBox i) (starSpoke_inOffsetBox j) h)

/-- Read the actual selected neighbors through one of the four rotated
canonical planar patterns. -/
theorem starTorus_neighbors_classify (hL : 3 ≤ L) (root : TorusVertex L L)
    (J : Finset (TorusVertex L L)) (hJ : J ⊆ (torusGraph L L).neighborFinset root)
    (hNe : J.Nonempty) (hCard : J.card ≤ 3) :
    ∃ shape turns : Fin 4, J = (starRepresentative shape).image
      (fun i ↦ starTorusChart root turns (starSpoke i)) ∧ J.card = starArity shape := by
  let read (i : Fin 4) := torusOffset root (starSpoke i)
  let dirs := (Finset.univ : Finset (Fin 4)).filter fun i ↦ read i ∈ J
  have hImage : dirs.image read = J := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      have hw := hJ hv
      rw [starTorus_neighborFinset hL root] at hw
      obtain ⟨i,_,hiv⟩ := Finset.mem_image.mp hw
      have hRead : read i = v := hiv
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hRead.symm ▸ hv⟩,hRead⟩
  have hDirsCard : dirs.card = J.card := by
    rw [← hImage, Finset.card_image_of_injective _ (starTorus_spoke_injective hL root)]
  have hDirsNe : dirs.Nonempty := Finset.card_pos.mp (hDirsCard.symm ▸ Finset.card_pos.mpr hNe)
  obtain ⟨shape,turns,hShape⟩ := starSpokes_classify dirs hDirsNe (hDirsCard.trans_le hCard)
  refine ⟨shape,turns,?_,?_⟩
  · rw [← hImage, hShape, Finset.image_image]
    simp only [Function.comp_def, read, starTorusChart, starQuarterTurn_spoke]
  · have hRot : Function.Injective (fun i : Fin 4 ↦ turns+i) := fun _ _ h ↦ add_left_cancel h
    rw [← hDirsCard, hShape, Finset.card_image_of_injective _ hRot, starRepresentative_card]

/-- Any cut with one deleted center and one to three selected edges is an
oriented image of a canonical planar star. -/
theorem starTorus_cut_classify (hL : 3 ≤ L) (c : Cut (torusGraph L L))
    (root : TorusVertex L L) (hRoot : c.removed = {root})
    (hNe : c.selected.Nonempty) (hCard : c.selected.card ≤ 3) :
    ∃ shape turns : Fin 4,
      c.removed = {starTorusChart root turns 0} ∧
      c.selected = (starRepresentativeEdges shape).image
        (fun e ↦ (starTorusChart root turns e.1, starTorusChart root turns e.2)) ∧
      c.selected.card = starArity shape := by
  let J := c.selected.image Prod.fst
  have hParent (e : TorusVertex L L × TorusVertex L L) (he : e ∈ c.selected) : e.2 = root := by
    have hr := (c.valid e he).2.2
    rw [hRoot, Finset.mem_singleton] at hr
    exact hr
  have hJ : J ⊆ (torusGraph L L).neighborFinset root := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact ((torusGraph L L).mem_neighborFinset _ _).mpr ((hParent e he) ▸ (c.valid e he).1.symm)
  have hJNe : J.Nonempty := hNe.image _
  have hJCard : J.card = c.selected.card :=
    Finset.card_image_of_injOn fun e he f hf hEq ↦ Prod.ext hEq ((hParent e he).trans (hParent f hf).symm)
  obtain ⟨shape,turns,hShape,hArity⟩ := starTorus_neighbors_classify hL root J hJ hJNe (hJCard.trans_le hCard)
  refine ⟨shape,turns,by simpa using hRoot,?_,hJCard.symm.trans hArity⟩
  have hEdges : c.selected = J.image (fun v ↦ (v,root)) := by
    ext e
    constructor
    · intro he
      exact Finset.mem_image.mpr ⟨e.1,Finset.mem_image_of_mem _ he,Prod.ext rfl (hParent e he).symm⟩
    · intro he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨f,hf,hEq⟩ := Finset.mem_image.mp hv
      have hEdge : (v, root) = f := Prod.ext hEq.symm (hParent f hf).symm
      rwa [hEdge]
  rw [hEdges,hShape,starRepresentativeEdges,Finset.image_image,Finset.image_image]
  simp only [Function.comp_def, starTorusChart_zero]

end PEPSProofs.ReadoutBorn.CheckerboardStar
