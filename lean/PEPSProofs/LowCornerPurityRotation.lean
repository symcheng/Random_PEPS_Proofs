import PEPSProofs.LowCornerPurityReadout
import PEPSProofs.FrontierHaarGraphProduct

/-! Each fresh neighbour contributes a physical and a virtual index
to a single Haar matrix. The graph action below fixes all other
indices, even when several bonds meet at the same neighbour. -/

open Matrix Finset MeasureTheory PEPSProofs.ReadoutBorn
open scoped Matrix Kronecker Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open FrontierFive.Cut (AtVertex)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed)

variable {D p : ℕ}

local notation "d" => c.fullDeletion x
local notation "S" => c.freshNeighbors x
local notation "White" => Cut.AugmentedSite d (S)
local notation "FreshWire" => Wires c x D p
local notation "OldWire" => Old c x D
local notation "Discard" => c.OtherTracedEdge x → Fin D
local notation "Config" => (FreshWire × OldWire) × (Discard)
local notation "Grouped" => Cut.GroupedLabels d (S) D p

theorem white_endpoint (i : c.FreshEdge x) :
    (d).exposedEndpoint (freshEdge c x hx i).val = (inputSites c x hx i).val := by
  apply Cut.exposedEndpoint_eq_of_incident
  let a := i.val.val.val.1
  let b := i.val.val.val.2
  change a = (if a = x then b else a) ∨ b = (if a = x then b else a)
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

def port (v : White) : (d).ExposedAt v.val :=
  let s := inputSites c x hx
  ⟨(freshEdge c x hx (s.symm v)).val,
    (white_endpoint c x hx _).trans (congrArg Subtype.val (s.apply_symm_apply v))⟩

theorem incident_fresh (e : (d).BoundaryEdge) (h : AtVertex x e.val) :
    ∃ i, (freshEdge c x hx i).val = e := by
  have hi := ((c.boundary_after_insert d x hx rfl e.val).mp e.property).resolve_left
    (fun k ↦ k.2 h)
  exact ⟨⟨⟨e.val, hi.1⟩, h⟩, rfl⟩

theorem port_unique (v : White) (e : (d).ExposedAt v.val)
    (h : AtVertex x e.val.val) : e = port c x hx v := by
  obtain ⟨i, hi⟩ := incident_fresh c x hx e.val h
  have hv : inputSites c x hx i = v := by
    apply Subtype.ext
    rw [← white_endpoint, hi]
    exact e.property
  apply Subtype.ext
  change e.val = (freshEdge c x hx ((inputSites c x hx).symm v)).val
  rw [← ((inputSites c x hx).eq_symm_apply.mpr hv)]
  exact hi.symm

include hx in
theorem exterior_old (v : (d).UnaugmentedSite S) (e : (d).ExposedAt v.val) :
    ¬ AtVertex x e.val.val := by
  intro h
  obtain ⟨i, hi⟩ := incident_fresh c x hx e.val h
  have he := white_endpoint c x hx i
  rw [hi, e.property] at he
  exact v.property (he.symm ▸ (inputSites c x hx i).property)

abbrev Untouched (D : ℕ) (v : White) :=
  {e : (d).ExposedAt v.val // e ≠ port c x hx v} → Fin D

open Classical in
def splitPort (v : White) :
    (d).EndpointRows v.val D p ≃ (Leg D p) × Untouched c x hx D v :=
  ((Equiv.prodComm _ _).trans ((Equiv.funSplitAt (port c x hx v) (Fin D)).prodCongr
    (Equiv.refl (Fin p)))).trans
      (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
        (Equiv.prodAssoc _ _ _).symm)

theorem local_front (v : White) (q : (d).EndpointRows v.val D p) :
    (splitPort (D := D) (p := p) c x hx v q).1 = (q.2 (port c x hx v), q.1) := by
  rfl

local instance (v : White) : DecidableEq (Untouched c x hx D v) := Classical.decEq _
local instance (v : White) : Fintype (Untouched c x hx D v) := by
  classical
  exact Pi.instFintype

def ports (W : Rotations (c.FreshEdge x) D p) : (d).EndpointUnitaries S D p :=
  fun v ↦
    let e := splitPort (D := D) (p := p) c x hx v
    let U := star (W ((inputSites c x hx).symm v))
    let I := Untouched c x hx D v
    ⟨(U.val ⊗ₖ (1 : Matrix I I ℂ)).submatrix e e, by
      exact Matrix.submatrix_equiv_mem_unitary.mpr
        (Matrix.kronecker_mem_unitary U.property (show (1 : Matrix I I ℂ) ∈ unitaryGroup I ℂ
          from one_mem _))⟩

def groupedIndex : Config ≃ Grouped :=
  ((childIndex c x hx D p).prodCongr (Equiv.refl (Discard))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        ((checkerboardChildReadoutIndex c x hx S).trans ((d).augmentedRegisterEquiv S))))

theorem grouped_child (A : SiteRows G D p) (U : Finset V) :
    let g := groupedIndex (D := D) (p := p) c x hx
    childState c x hx A U = partialTraceRight (((d).groupedDensity A U S).submatrix g g) := by
  intro g
  ext a b
  simp only [childState, checkerboardChildAugmentedMarginal, partialTraceRight_apply,
    Cut.groupedDensity, Matrix.submatrix_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [g, groupedIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem grouped_front (a : FreshWire) (r : OldWire) (t : Discard) (v : White) :
    let g := groupedIndex (D := D) (p := p) c x hx
    (splitPort (D := D) (p := p) c x hx v ((g ((a, r), t)).1 v)).1 =
      a ((inputSites c x hx).symm v) := by
  intro g
  let i := (inputSites c x hx).symm v
  let u := (c.splitOtherSelection (D := D) x).symm (r, t)
  have he := congrArg (fun y ↦ y.1 i) ((c.splitChildBoundary d x hx rfl).apply_symm_apply
    ((registers _ D p a).1, u))
  rw [local_front]
  exact Prod.ext he rfl

theorem grouped_old (a b : FreshWire) (r : OldWire) (t : Discard) (e : (d).BoundaryEdge)
    (he : ¬ AtVertex x e.val) :
    let u := (c.splitOtherSelection (D := D) x).symm (r, t)
    (c.splitChildBoundary d x hx rfl).symm ((registers _ D p a).1, u) e =
      (c.splitChildBoundary d x hx rfl).symm ((registers _ D p b).1, u) e := by
  intro u
  unfold Cut.splitChildBoundary
  simp only [Equiv.symm_trans_apply, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right he]
  rfl

theorem grouped_back (a b : FreshWire) (r : OldWire) (t : Discard) (v : White) :
    let g := groupedIndex (D := D) (p := p) c x hx
    let f := splitPort (D := D) (p := p) c x hx v
    (f ((g ((a, r), t)).1 v)).2 = (f ((g ((b, r), t)).1 v)).2 := by
  intro g f
  funext e
  exact grouped_old c x hx a b r t e.val.val
    fun h ↦ e.property (port_unique c x hx v e.val h)

theorem grouped_exterior (a b : FreshWire) (r : OldWire) (t : Discard) :
    let g := groupedIndex (D := D) (p := p) c x hx
    (g ((a, r), t)).2 = (g ((b, r), t)).2 := by
  intro g
  funext v e
  exact grouped_old c x hx a b r t e.val (exterior_old c x hx v e)

local instance (v : White) : DecidableEq ((d).EndpointRows v.val D p) := Classical.decEq _

variable (W : Rotations (c.FreshEdge x) D p)

set_option maxHeartbeats 650000 in
theorem port_entry (a b : FreshWire) (r s : OldWire) (t u : Discard) (v : White) :
    let g := groupedIndex (D := D) (p := p) c x hx
    let i := (inputSites c x hx).symm v
    let I := (d).EndpointRows v.val D p
    (ports c x hx W v).val ((g ((a,r),t)).1 v) ((g ((b,s),u)).1 v) =
      (star (W i)).val (a i) (b i) *
        (1 : Matrix I I ℂ) ((g ((b,r),t)).1 v) ((g ((b,s),u)).1 v) := by
  intro g i I
  let f := splitPort (D := D) (p := p) c x hx v
  simp only [g, ports, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, grouped_front]
  refine congrArg ((star (W i)).val (a i) (b i) * ·) ?_
  have he : (g ((b,r),t)).1 v = (g ((b,s),u)).1 v ↔
      (f ((g ((b,r),t)).1 v)).2 = (f ((g ((b,s),u)).1 v)).2 := by
    rw [← f.injective.eq_iff, Prod.ext_iff, grouped_front, grouped_front]
    simp
  have hback := grouped_back c x hx a b r t v
  dsimp only at hback
  simp only [g, f] at he
  simp only [g, Matrix.one_apply, hback, he]

def familyAction : Matrix Grouped Grouped ℂ :=
  (d).familyMatrix S (fun v ↦ (ports c x hx W v).val) ⊗ₖ
    (1 : Matrix ((d).ExteriorLabels S D) ((d).ExteriorLabels S D) ℂ)

def wireK : FreshJoint (c.FreshEdge x) D p :=
  rectKronecker fun i ↦ (star (W i)).val

theorem family_entry (a b : FreshWire) (r s : OldWire) (t u : Discard) :
    let g := groupedIndex (D := D) (p := p) c x hx
    let Y := (d).FamilyRows S D p
    (d).familyMatrix S (fun v ↦ (ports c x hx W v).val)
      (g ((a,r),t)).1 (g ((b,s),u)).1 =
      wireK c x W a b * (1 : Matrix Y Y ℂ) (g ((b,r),t)).1 (g ((b,s),u)).1 := by
  intro g Y
  rw [← (d).familyMatrix_one (D := D) (p := p) S]
  simp only [Cut.familyMatrix, Matrix.of_apply, g]
  have he (v) := port_entry c x hx W a b r s t u v
  dsimp only at he
  simp_rw [he]
  rw [prod_mul_distrib]
  exact congrArg (· * _) ((inputSites c x hx).symm.prod_comp
    fun i ↦ (star (W i)).val (a i) (b i))

def wireKOld :=
  wireK c x W ⊗ₖ (1 : Matrix OldWire OldWire ℂ)

set_option maxHeartbeats 1000000 in
theorem family_action :
    let g := groupedIndex (D := D) (p := p) c x hx
    (familyAction c x hx W).submatrix g g =
      wireKOld c x W ⊗ₖ (1 : Matrix (Discard) (Discard) ℂ) := by
  intro g
  ext ⟨⟨a,r⟩,t⟩ ⟨⟨b,s⟩,u⟩
  have he := family_entry c x hx W a b r s t u
  have ho := grouped_exterior c x hx a b r t
  dsimp only at he ho
  simp only [familyAction, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, g, he, ho,
    wireKOld, Matrix.one_apply, mul_assoc]
  have hh : ((g ((b,r),t)).2 = (g ((b,s),u)).2 ∧ (g ((b,r),t)).1 = (g ((b,s),u)).1) ↔
      t = u ∧ r = s := by
    rw [and_comm, ← Prod.ext_iff, g.injective.eq_iff, and_comm]
    simp
  simp only [g] at hh
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero, ← ite_and, hh]

set_option maxHeartbeats 1000000 in
theorem child_action (A A' : SiteRows G D p) (U : Finset V)
    (h : (d).groupedDensity A' U S = familyAction c x hx W *
      (d).groupedDensity A U S * (familyAction c x hx W)ᴴ) :
    childState c x hx A' U = wireKOld c x W * childState c x hx A U * (wireKOld c x W)ᴴ := by
  let g := groupedIndex (D := D) (p := p) c x hx
  rw [grouped_child, grouped_child, h,
    ← Matrix.submatrix_mul_equiv _ _ g g g, ← Matrix.submatrix_mul_equiv _ _ g g g,
    ← Matrix.conjTranspose_submatrix, family_action, Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ (by simp)]

/-- A single measure-preserving change of the graph rows works
simultaneously for the purity and for both error states. -/
theorem graph_rotation :
    ∃ R, MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      ∀ U, S ⊆ U → ∀ z,
        let K := wireKOld c x W
        childState c x hx (gaussianGraphRows (R z)) U =
          K * childState c x hx (gaussianGraphRows z) U * Kᴴ := by
  obtain ⟨as, has⟩ := (d).exists_series_action_eq_family (S) (ports c x hx W)
  refine ⟨(d).rotateGraphSeries (S) as, (d).rotateGraphSeries_measurePreserving (S) as, ?_⟩
  intro U hU z K
  apply child_action c x hx W
  have he := (d).groupedDensity_rotateSeries U (S) hU as z
  dsimp only at he
  rw [has] at he
  exact he

end PEPSProofs.LowCorner
