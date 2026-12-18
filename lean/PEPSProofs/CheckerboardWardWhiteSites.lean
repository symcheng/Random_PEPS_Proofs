import PEPSProofs.CheckerboardWardFubini
import PEPSProofs.CheckerboardMixedSpectatorReadout
import PEPSProofs.CheckerboardRootHaarSpectatorTrace
import PEPSProofs.CheckerboardStartingEndpoint

/-! The white unitary acts on the fresh bond and the physical label.
Other exposed bonds at the same endpoint stay fixed. -/

open Matrix Finset MeasureTheory
open scoped Matrix Kronecker Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (AtVertex)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed)

variable {p : ℕ}

local notation "d" => c.fullDeletion x
local notation "S" => c.freshNeighbors x
local notation "White" => Cut.AugmentedSite d (S)
local notation "Wires" => CbWardWhiteRegister c x p
local notation "Old" => CbWardOld c x
local notation "Discard" => c.OtherTracedEdge x → Fin 6
local notation "Config" => (Wires × Old) × (Discard)
local notation "Grouped" => Cut.GroupedLabels d (S) 6 p

theorem cbWard_white_endpoint (i : c.FreshEdge x) :
    (d).exposedEndpoint (cbWardFreshEdge c x hx i).val = (cbWardWhiteSites c x hx i).val := by
  apply Cut.exposedEndpoint_eq_of_incident
  let a := i.val.val.val.1
  let b := i.val.val.val.2
  change a = (if a = x then b else a) ∨ b = (if a = x then b else a)
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

def cbWardPort (v : White) : (d).ExposedAt v.val :=
  let s := cbWardWhiteSites c x hx
  ⟨(cbWardFreshEdge c x hx (s.symm v)).val,
    (cbWard_white_endpoint c x hx _).trans (congrArg Subtype.val (s.apply_symm_apply v))⟩

theorem cbWard_incident_fresh (e : (d).BoundaryEdge) (h : AtVertex x e.val) :
    ∃ i, (cbWardFreshEdge c x hx i).val = e := by
  have hi := ((c.boundary_after_insert d x hx rfl e.val).mp e.property).resolve_left
    (fun k ↦ k.2 h)
  exact ⟨⟨⟨e.val, hi.1⟩, h⟩, rfl⟩

theorem cbWard_port_unique (v : White) (e : (d).ExposedAt v.val)
    (h : AtVertex x e.val.val) : e = cbWardPort c x hx v := by
  obtain ⟨i, hi⟩ := cbWard_incident_fresh c x hx e.val h
  have hv : cbWardWhiteSites c x hx i = v := by
    apply Subtype.ext
    rw [← cbWard_white_endpoint, hi]
    exact e.property
  apply Subtype.ext
  change e.val = (cbWardFreshEdge c x hx ((cbWardWhiteSites c x hx).symm v)).val
  rw [← ((cbWardWhiteSites c x hx).eq_symm_apply.mpr hv)]
  exact hi.symm

include hx in
theorem cbWard_exterior_old (v : (d).UnaugmentedSite S) (e : (d).ExposedAt v.val) :
    ¬ AtVertex x e.val.val := by
  intro h
  obtain ⟨i, hi⟩ := cbWard_incident_fresh c x hx e.val h
  have he := cbWard_white_endpoint c x hx i
  rw [hi, e.property] at he
  exact v.property (he.symm ▸ (cbWardWhiteSites c x hx i).property)

abbrev CbWardUntouched (v : White) :=
  {e : (d).ExposedAt v.val // e ≠ cbWardPort c x hx v} → Fin 6

open Classical in
def cbWardLocal (v : White) :
    (d).EndpointRows v.val 6 p ≃ (HigherWard.White p) × CbWardUntouched c x hx v :=
  ((Equiv.prodComm _ _).trans ((Equiv.funSplitAt (cbWardPort c x hx v) (Fin 6)).prodCongr
    (Equiv.refl (Fin p)))).trans
      (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
        (Equiv.prodAssoc _ _ _).symm)

theorem cbWard_local_front (v : White) (q : (d).EndpointRows v.val 6 p) :
    (cbWardLocal (p := p) c x hx v q).1 = (q.2 (cbWardPort c x hx v), q.1) := by
  rfl

local instance (v : White) : DecidableEq (CbWardUntouched c x hx v) := Classical.decEq _
local instance (v : White) : Fintype (CbWardUntouched c x hx v) := by
  classical
  exact Pi.instFintype

def cbWardPorts (W : HigherWard.Rotations (c.FreshEdge x) p) : (d).EndpointUnitaries S 6 p :=
  fun v ↦
    let e := cbWardLocal (p := p) c x hx v
    let U := star (W ((cbWardWhiteSites c x hx).symm v))
    let I := CbWardUntouched c x hx v
    ⟨(U.val ⊗ₖ (1 : Matrix I I ℂ)).submatrix e e, by
      exact Matrix.submatrix_equiv_mem_unitary.mpr
        (Matrix.kronecker_mem_unitary U.property (show (1 : Matrix I I ℂ) ∈ unitaryGroup I ℂ
          from one_mem _))⟩

def cbWardGroupedIndex : Config ≃ Grouped :=
  ((cbWardChildIndex c x hx p).prodCongr (Equiv.refl (Discard))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        ((checkerboardChildReadoutIndex c x hx S).trans ((d).augmentedRegisterEquiv S))))

theorem cbWard_grouped_child (A : SiteRows G 6 p) (U : Finset V) :
    let g := cbWardGroupedIndex (p := p) c x hx
    cbWardChild c x hx A U = partialTraceRight (((d).groupedDensity A U S).submatrix g g) := by
  intro g
  ext a b
  simp only [cbWardChild, checkerboardChildAugmentedMarginal, partialTraceRight_apply,
    Cut.groupedDensity, Matrix.submatrix_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [g, cbWardGroupedIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem cbWard_grouped_front (a : Wires) (r : Old) (t : Discard) (v : White) :
    let g := cbWardGroupedIndex (p := p) c x hx
    (cbWardLocal (p := p) c x hx v ((g ((a, r), t)).1 v)).1 =
      a ((cbWardWhiteSites c x hx).symm v) := by
  intro g
  let i := (cbWardWhiteSites c x hx).symm v
  let u := (c.splitOtherSelection (D := 6) x).symm (r, t)
  have he := congrArg (fun y ↦ y.1 i) ((c.splitChildBoundary d x hx rfl).apply_symm_apply
    ((cbWardRegisters _ p a).1, u))
  rw [cbWard_local_front]
  exact Prod.ext he rfl

theorem cbWard_grouped_old (a b : Wires) (r : Old) (t : Discard) (e : (d).BoundaryEdge)
    (he : ¬ AtVertex x e.val) :
    let u := (c.splitOtherSelection (D := 6) x).symm (r, t)
    (c.splitChildBoundary d x hx rfl).symm ((cbWardRegisters _ p a).1, u) e =
      (c.splitChildBoundary d x hx rfl).symm ((cbWardRegisters _ p b).1, u) e := by
  intro u
  unfold Cut.splitChildBoundary
  simp only [Equiv.symm_trans_apply, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right he]
  rfl

theorem cbWard_grouped_back (a b : Wires) (r : Old) (t : Discard) (v : White) :
    let g := cbWardGroupedIndex (p := p) c x hx
    let f := cbWardLocal (p := p) c x hx v
    (f ((g ((a, r), t)).1 v)).2 = (f ((g ((b, r), t)).1 v)).2 := by
  intro g f
  funext e
  exact cbWard_grouped_old c x hx a b r t e.val.val
    fun h ↦ e.property (cbWard_port_unique c x hx v e.val h)

theorem cbWard_grouped_exterior (a b : Wires) (r : Old) (t : Discard) :
    let g := cbWardGroupedIndex (p := p) c x hx
    (g ((a, r), t)).2 = (g ((b, r), t)).2 := by
  intro g
  funext v e
  exact cbWard_grouped_old c x hx a b r t e.val (cbWard_exterior_old c x hx v e)

local instance (v : White) : DecidableEq ((d).EndpointRows v.val 6 p) := Classical.decEq _

variable (W : HigherWard.Rotations (c.FreshEdge x) p)

set_option maxHeartbeats 650000 in
theorem cbWard_port_entry (a b : Wires) (r s : Old) (t u : Discard) (v : White) :
    let g := cbWardGroupedIndex (p := p) c x hx
    let i := (cbWardWhiteSites c x hx).symm v
    let I := (d).EndpointRows v.val 6 p
    (cbWardPorts c x hx W v).val ((g ((a,r),t)).1 v) ((g ((b,s),u)).1 v) =
      (star (W i)).val (a i) (b i) *
        (1 : Matrix I I ℂ) ((g ((b,r),t)).1 v) ((g ((b,s),u)).1 v) := by
  intro g i I
  let f := cbWardLocal (p := p) c x hx v
  simp only [g, cbWardPorts, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, cbWard_grouped_front]
  refine congrArg ((star (W i)).val (a i) (b i) * ·) ?_
  have he : (g ((b,r),t)).1 v = (g ((b,s),u)).1 v ↔
      (f ((g ((b,r),t)).1 v)).2 = (f ((g ((b,s),u)).1 v)).2 := by
    rw [← f.injective.eq_iff, Prod.ext_iff, cbWard_grouped_front, cbWard_grouped_front]
    simp
  have hback := cbWard_grouped_back c x hx a b r t v
  dsimp only at hback
  simp only [g, f] at he
  simp only [g, Matrix.one_apply, hback, he]

def cbWardFamilyAction : Matrix Grouped Grouped ℂ :=
  (d).familyMatrix S (fun v ↦ (cbWardPorts c x hx W v).val) ⊗ₖ
    (1 : Matrix ((d).ExteriorLabels S 6) ((d).ExteriorLabels S 6) ℂ)

def cbWardK : HigherWard.Op (c.FreshEdge x) p :=
  rectKronecker fun i ↦ (star (W i)).val

theorem cbWard_family_entry (a b : Wires) (r s : Old) (t u : Discard) :
    let g := cbWardGroupedIndex (p := p) c x hx
    let Y := (d).FamilyRows S 6 p
    (d).familyMatrix S (fun v ↦ (cbWardPorts c x hx W v).val)
      (g ((a,r),t)).1 (g ((b,s),u)).1 =
      cbWardK c x W a b * (1 : Matrix Y Y ℂ) (g ((b,r),t)).1 (g ((b,s),u)).1 := by
  intro g Y
  rw [← (d).familyMatrix_one (D := 6) (p := p) S]
  simp only [Cut.familyMatrix, Matrix.of_apply, g]
  have he (v) := cbWard_port_entry c x hx W a b r s t u v
  dsimp only at he
  simp_rw [he]
  rw [prod_mul_distrib]
  exact congrArg (· * _) ((cbWardWhiteSites c x hx).symm.prod_comp
    fun i ↦ (star (W i)).val (a i) (b i))

def cbWardKOld :=
  cbWardK c x W ⊗ₖ (1 : Matrix Old Old ℂ)

set_option maxHeartbeats 1000000 in
theorem cbWard_family_action :
    let g := cbWardGroupedIndex (p := p) c x hx
    (cbWardFamilyAction c x hx W).submatrix g g =
      cbWardKOld c x W ⊗ₖ (1 : Matrix (Discard) (Discard) ℂ) := by
  intro g
  ext ⟨⟨a,r⟩,t⟩ ⟨⟨b,s⟩,u⟩
  have he := cbWard_family_entry c x hx W a b r s t u
  have ho := cbWard_grouped_exterior c x hx a b r t
  dsimp only at he ho
  simp only [cbWardFamilyAction, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, g, he, ho,
    cbWardKOld, Matrix.one_apply, mul_assoc]
  have hh : ((g ((b,r),t)).2 = (g ((b,s),u)).2 ∧ (g ((b,r),t)).1 = (g ((b,s),u)).1) ↔
      t = u ∧ r = s := by
    rw [and_comm, ← Prod.ext_iff, g.injective.eq_iff, and_comm]
    simp
  simp only [g] at hh
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero, ← ite_and, hh]

set_option maxHeartbeats 1000000 in
theorem cbWard_child_action (A A' : SiteRows G 6 p) (U : Finset V)
    (h : (d).groupedDensity A' U S = cbWardFamilyAction c x hx W *
      (d).groupedDensity A U S * (cbWardFamilyAction c x hx W)ᴴ) :
    cbWardChild c x hx A' U = cbWardKOld c x W * cbWardChild c x hx A U * (cbWardKOld c x W)ᴴ := by
  let g := cbWardGroupedIndex (p := p) c x hx
  rw [cbWard_grouped_child, cbWard_grouped_child, h,
    ← Matrix.submatrix_mul_equiv _ _ g g g, ← Matrix.submatrix_mul_equiv _ _ g g g,
    ← Matrix.conjTranspose_submatrix, cbWard_family_action, Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ (by simp)]

set_option maxHeartbeats 1300000 in
/-- One rotation of the graph works for all compared profiles at once.
The two normalizations in the Born weight are both preserved. -/
theorem cbWard_white_rotation (H : Finset V) (h : H → Fin p)
    (hH : ∀ v ∈ S, v ∉ H) :
    ∃ R, MeasurePreserving R (gaussianGraphLaw G 6 p) (gaussianGraphLaw G 6 p) ∧
      ∀ U, S ⊆ U → ∀ z,
        let A := gaussianGraphRows z
        let A' := gaussianGraphRows (R z)
        let K := cbWardKOld c x W
        bornTiltWeight A' H (U \ (d).removed) h = bornTiltWeight A H (U \ (d).removed) h ∧
        cbWardChild c x hx A' U = K * cbWardChild c x hx A U * Kᴴ ∧
        cbWardChild c x hx (bornDefectRows A' H h) U =
          K * cbWardChild c x hx (bornDefectRows A H h) U * Kᴴ := by
  let L := cbWardPorts c x hx W
  have hw (v : White) (A : SiteRows G 6 p) :
      bornDefectRows ((d).rotatedEndpointRows v.val (L v).val A) H h =
        (d).rotatedEndpointRows v.val (L v).val (bornDefectRows A H h) :=
    checkerboard_starting_commute d v.val H h (L v).val
      (fun hv ↦ (hH _ v.property hv).elim) A
  obtain ⟨R, hR, _, hr⟩ := checkerboardFamilyRotation_cutTraces d S H h L L hw
  refine ⟨R, hR, ?_⟩
  intro U hU z A A' K
  have ht := hr U hU z
  dsimp only at ht
  refine ⟨?_, cbWard_child_action c x hx W A A' U ht.2.2.1,
    cbWard_child_action c x hx W _ _ U ht.2.2.2⟩
  rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio
    (by decide : 6 ≠ 0) d, partialContraction_ratio_eq_cutGram_trace_ratio (by decide : 6 ≠ 0) d,
    ht.1, ht.2.1]

end PEPSProofs.ReadoutBorn
