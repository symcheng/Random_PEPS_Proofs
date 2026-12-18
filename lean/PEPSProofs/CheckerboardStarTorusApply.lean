import PEPSProofs.CheckerboardStarTorusIteration

/-! Apply legal planar deletion choices to the actual torus under the
same chart, retaining the complete oriented child cut. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- Each planar deletion choice at a selected root gives exactly the
corresponding legal torus child, with the same input cardinalities,
oriented cut and profiles in the enlarged chart. -/
theorem starTorus_apply_planar_child {r : ℕ} (hL : 2*(r+2) < L)
    (root : TorusVertex L L) (turns : Fin 4) (x : ℤ × ℤ)
    (c : Cut (torusGraph L L)) (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hx : x ∈ E.image Prod.fst) (K : Finset (ℤ × ℤ))
    (hK : K ⊆ starPlanarFresh (starPlanarTrim R E) x) (keep : Bool) :
    let chart := starTorusChart root turns
    let trimmed := c.trimForStar
    let inputs := K.image chart
    chart x ∈ c.selected.image Prod.fst ∧
    ∃ hInput : inputs ⊆ trimmed.freshNeighbors (chart x),
      let child := trimmed.eraseRoot (chart x) inputs hInput keep
      let nextR := insert x (starPlanarTrim R E)
      let nextE := starPlanarChildEdges E x K keep
      inputs.card = K.card ∧
      (trimmed.freshNeighbors (chart x)).card = (starPlanarFresh (starPlanarTrim R E) x).card ∧
      trimmed.profile (chart x) = starPlanarProfile (starPlanarTrim R E) E x ∧
      child.removed = nextR.image chart ∧
      child.selected = nextE.image (starTorusEdgeChart root turns) ∧
      (∀ p ∈ nextR, inOffsetBox (r+1) p) ∧
      (∀ e ∈ nextE, inOffsetBox (r+1) e.1 ∧ inOffsetBox (r+1) e.2) ∧
      ∀ p, inOffsetBox (r+1) p → child.profile (chart p) = starPlanarProfile nextR nextE p := by
  let chart := starTorusChart root turns
  let T := starPlanarTrim R E
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  have hBox : inOffsetBox r e.1 := (hE e he).1
  have hRoot : chart e.1 ∈ c.selected.image Prod.fst := by
    rw [hSelected, Finset.image_image]
    exact Finset.mem_image_of_mem _ he
  have hTrim := starTorus_trim_transport (r := r) (by omega) root turns c R E hRemoved hSelected
    hR (fun f hf ↦ (hE f hf).1)
  have hT (p : ℤ × ℤ) (hp : p ∈ T) : inOffsetBox r p := by
    classical
    apply hR p
    exact (Finset.filter_subset _ _ : T ⊆ R) hp
  have hFresh := starTorus_fresh_transport (r := r) (by omega) root turns e.1 hBox
    c.trimForStar T hTrim.1 hT
  have hInput : K.image chart ⊆ c.trimForStar.freshNeighbors (chart e.1) := by
    rw [hFresh]
    exact Finset.image_subset_image hK
  obtain ⟨K',hK',hKI,hKCard,hR',hE',hRBox',hEBox'⟩ :=
    starTorus_child_transport (r := r) (by omega) root turns e.1 hBox
      c.trimForStar T E hTrim.1 hTrim.2 hT hE (K.image chart) hInput keep
  have hFreshBox (p : ℤ × ℤ) (hp : p ∈ starPlanarFresh T e.1) : inOffsetBox (r+1) p :=
    starPlanarNeighbors_inOffsetBox hBox (Finset.mem_sdiff.mp hp).1
  have hInj : Set.InjOn chart (starPlanarFresh T e.1 : Set (ℤ × ℤ)) := by
    intro p hp q hq hEq
    exact starTorusChart_injOn (r := r+1) (by omega) root turns (hFreshBox p hp) (hFreshBox q hq) hEq
  have heK : K' = K := (Finset.image_eq_image_iff_of_injOn hInj hK' hK).mp hKI
  subst K'
  have hFreshCard : (c.trimForStar.freshNeighbors (chart e.1)).card = (starPlanarFresh T e.1).card := by
    rw [hFresh, Finset.card_image_of_injOn hInj]
  have hRootProfile : c.trimForStar.profile (chart e.1) = starPlanarProfile T E e.1 :=
    starTorus_profile_transport (r := r) (by omega) root turns e.1 hBox c.trimForStar T E
      hTrim.1 hTrim.2 hT hE
  refine ⟨hRoot,hInput,hKCard.symm,hFreshCard,hRootProfile,hR',hE',hRBox',hEBox',?_⟩
  intro p hp
  exact starTorus_profile_transport (r := r+1) (by omega) root turns p hp _ _ _ hR' hE' hRBox' hEBox'

/-- Every planned planar trace induces an actual torus trace in the same
fixed chart. The terminal cut and all its local profiles match exactly. -/
theorem starTorus_apply_planar_trace {r n : ℕ} (root : TorusVertex L L) (turns : Fin 4)
    (start : Cut (torusGraph L L))
    (R₀ R : Finset (ℤ × ℤ)) (E₀ E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : start.removed = R₀.image (starTorusChart root turns))
    (hSelected : start.selected = E₀.image (starTorusEdgeChart root turns))
    (hR₀ : ∀ p ∈ R₀, inOffsetBox r p) (hE₀ : ∀ e ∈ E₀, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (trace : StarPlanarTrace R₀ E₀ n R E) (hL : 2*(r+n+1) < L) :
    ∃ finish, StarTorusTrace start n finish ∧
      finish.removed = R.image (starTorusChart root turns) ∧
      finish.selected = E.image (starTorusEdgeChart root turns) ∧
      (∀ p ∈ R, inOffsetBox (r+n) p) ∧ (∀ e ∈ E, inOffsetBox (r+n) e.1 ∧ inOffsetBox (r+n) e.2) ∧
      ∀ p, inOffsetBox (r+n) p → finish.profile (starTorusChart root turns p) = starPlanarProfile R E p := by
  induction trace with
  | initial =>
    refine ⟨start,.initial,hRemoved,hSelected,hR₀,hE₀,?_⟩
    intro p hp
    exact starTorus_profile_transport (r := r) (by omega) root turns p hp start R₀ E₀ hRemoved hSelected hR₀ hE₀
  | @deletion n R E prefixTrace x hx K hK keep ih =>
    obtain ⟨c,hTrace,hR,hE,hRBox,hEBox,hProfile⟩ := ih (by omega)
    obtain ⟨hRoot,hInput,hCard,hFreshCard,hRootProfile,hChildR,hChildE,hChildRBox,hChildEBox,hChildProfile⟩ :=
      starTorus_apply_planar_child (r := r+n) (by omega) root turns x c R E hR hE hRBox hEBox hx K hK keep
    refine ⟨_, .deletion hTrace (starTorusChart root turns x) hRoot
      (K.image (starTorusChart root turns)) hInput keep, ?_⟩
    exact ⟨hChildR,hChildE,hChildRBox,hChildEBox,hChildProfile⟩

/-- The initial isolated torus star admits fixed planar coordinates for
every planned branch of up to ten deletions. -/
theorem starTorus_apply_depth10 (hL : 25 ≤ L) (root : TorusVertex L L)
    (start : Cut (torusGraph L L)) (hCenter : start.removed = {root})
    (hNonempty : start.selected.Nonempty) (hArity : start.selected.card ≤ 3) :
    ∃ shape turns : Fin 4,
      start.removed = ({0} : Finset (ℤ × ℤ)).image (starTorusChart root turns) ∧
      start.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart root turns) ∧
      ∀ (n : ℕ) (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))),
        n ≤ 10 → StarPlanarTrace {0} (starRepresentativeEdges shape) n R E →
        ∃ finish, StarTorusTrace start n finish ∧
          finish.removed = R.image (starTorusChart root turns) ∧
          finish.selected = E.image (starTorusEdgeChart root turns) ∧
          (∀ p ∈ R, inOffsetBox (1+n) p) ∧ (∀ e ∈ E, inOffsetBox (1+n) e.1 ∧ inOffsetBox (1+n) e.2) ∧
          ∀ p, inOffsetBox (1+n) p → finish.profile (starTorusChart root turns p) = starPlanarProfile R E p := by
  obtain ⟨shape,turns,hR,hE,hSize⟩ := starTorus_cut_classify (by omega) start root hCenter hNonempty hArity
  have hR' : start.removed = ({0} : Finset (ℤ × ℤ)).image (starTorusChart root turns) := by
    rwa [Finset.image_singleton]
  have hE' : start.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart root turns) := hE
  have hBoxE (e : (ℤ × ℤ) × (ℤ × ℤ)) (he : e ∈ starRepresentativeEdges shape) :
      inOffsetBox 1 e.1 ∧ inOffsetBox 1 e.2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨starSpoke_inOffsetBox i, by simp [inOffsetBox]⟩
  refine ⟨shape,turns,hR',hE',?_⟩
  intro n R E hn trace
  exact starTorus_apply_planar_trace (r := 1) root turns start {0} R (starRepresentativeEdges shape) E
    hR' hE' (by simp [inOffsetBox]) hBoxE trace (by omega)

end PEPSProofs.ReadoutBorn.CheckerboardStar
