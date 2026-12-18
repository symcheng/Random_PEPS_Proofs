import PEPSProofs.CheckerboardMixedSpectatorProductTransport

/-! Exact register identities relating the actual signed readout to the
mixed numbered cavity used in the fixed-covariance Wick estimate. -/

open Matrix
open scoped Matrix BigOperators Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierFive.Cut (AtVertex)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev WickGroupedLabels (c : Cut G) (x : V) (D p : ℕ) :=
  (c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p

private abbrev WickChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private abbrev WickChildExterior (c : Cut G) (x : V) :=
  (c.fullDeletion x).UnaugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

set_option maxHeartbeats 1400000 in
/-- The fresh coordinates retained by mixed Wick compression are exactly
the fresh coordinates in the actual signed readout. -/
theorem checkerboardMovedExteriorFreshIndex_readout_fresh (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (a : WickGroupedLabels c x D p) :
    ((checkerboardMovedExteriorFreshIndex (D := D) c x hx)
      ((checkerboardBornMovedChart c x hx D p) a).2).1 =
        ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).1.1 := by
  classical
  funext i
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let k := (c.deletionSelectedFreshEquiv x hx).symm i
  let e : d.BoundaryEdge := k.val.val
  let w : d.Remaining := d.exposedEndpoint e
  let f : d.ExposedAt w := ⟨e, rfl⟩
  let q := (d.augmentedRegisterEquiv (D := D) (p := p) S).symm a
  have hRight : ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).1.1 i = q.1 e := rfl
  rw [hRight]
  unfold checkerboardMovedExteriorFreshIndex
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodAssoc_symm_apply,
    Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.piCurry_symm_apply, Sigma.uncurry,
    Equiv.piEquivPiSubtypeProd_symm_apply]
  split
  · rename_i hw
    let v : WickChildSpectator c x := ⟨w, hw⟩
    exact (congrArg (fun z : WickGroupedLabels c x D p ↦ (z.1 v).2 f)
      ((d.augmentedRegisterEquiv (D := D) (p := p) S).apply_symm_apply a)).symm
  · rename_i hw
    let v : WickChildExterior c x := ⟨w, hw⟩
    exact (congrArg (fun z : WickGroupedLabels c x D p ↦ z.2 v f)
      ((d.augmentedRegisterEquiv (D := D) (p := p) S).apply_symm_apply a)).symm

private abbrev exteriorTraced (c : Cut G) (x : V) :=
  {i : c.OtherTracedEdge x // (c.exposedEndpoint i.val.val).val ∉ (checkerboardSpectatorCut c x).selectedEndpoints}

private abbrev exteriorOldLeg (c : Cut G) (x : V) :=
  (v : WickChildExterior c x) × {i : (c.fullDeletion x).ExposedAt v.val // ¬ AtVertex x i.val.val}

private theorem oldBoundary_endpoint (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (e : (c.fullDeletion x).BoundaryEdge) (he : ¬ AtVertex x e.val) :
    let b : c.BoundaryEdge := ⟨e.val,
      ((Cut.boundary_after_insert c (c.fullDeletion x) x hx rfl e.val).mp e.property).resolve_right
        (fun h ↦ he h.2) |>.1⟩
    (c.exposedEndpoint b).val = ((c.fullDeletion x).exposedEndpoint e).val := by
  intro b
  let d := c.fullDeletion x
  let w := d.exposedEndpoint e
  have hw := d.exposedEndpoint_incident e
  exact congrArg Subtype.val
    (c.exposedEndpoint_eq_of_incident (c.beforeDeletion d x rfl w) b hw)

set_option maxHeartbeats 700000 in
private def exteriorTracedEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    exteriorOldLeg c x ≃ exteriorTraced c x where
  toFun z := by
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := z.2.val.val
    let hOld := ((Cut.boundary_after_insert c d x hx rfl e.val).mp e.property).resolve_right
      (fun h ↦ z.2.property h.2)
    let b : c.BoundaryEdge := ⟨e.val, hOld.1⟩
    have hEnd : (c.exposedEndpoint b).val = z.1.val.val :=
      (oldBoundary_endpoint c x hx e z.2.property).trans (congrArg Subtype.val z.2.val.property)
    have hExt : (c.exposedEndpoint b).val ∉ S := hEnd.symm ▸ z.1.property
    have hTrace : ¬ c.IsSelected b := by
      intro hb
      have hIn := c.exposedEndpoint_mem_selectedEndpoints ⟨b, hb⟩
      have hNe : (c.exposedEndpoint b).val ≠ x := by
        intro h
        exact z.1.val.property (Finset.mem_insert.mpr (Or.inl (hEnd.symm.trans h)))
      apply hExt
      change (c.exposedEndpoint b).val ∈ (checkerboardSpectatorCut c x).selectedEndpoints
      rw [checkerboardSpectatorCut_endpoints]
      exact Finset.mem_erase.mpr ⟨hNe, hIn⟩
    exact ⟨⟨⟨b, z.2.property⟩, hTrace⟩, hExt⟩
  invFun z := by
    let d := c.fullDeletion x
    let b := z.val.val.val
    let e : d.BoundaryEdge := ⟨b.val, (Cut.boundary_after_insert c d x hx rfl b.val).mpr
      (Or.inl ⟨b.property, z.val.val.property⟩)⟩
    have hExt : (d.exposedEndpoint e).val ∉ (checkerboardSpectatorCut c x).selectedEndpoints :=
      (oldBoundary_endpoint c x hx e z.val.val.property) ▸ z.property
    exact ⟨⟨d.exposedEndpoint e, hExt⟩, ⟨⟨e, rfl⟩, z.val.val.property⟩⟩
  left_inv z := by
    obtain ⟨⟨v, hv⟩, ⟨⟨e, he⟩, hNot⟩⟩ := z
    change (c.fullDeletion x).exposedEndpoint e = v at he
    subst v
    rfl
  right_inv z := rfl

set_option maxHeartbeats 850000 in
/-- An old exterior leg has the same label in the actual traced readout
as in the old part of the moved/exterior chart. -/
private theorem movedExterior_readout_traced (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : WickGroupedLabels c x D p) (z : exteriorOldLeg c x) :
    ((checkerboardMovedExteriorFreshIndex (D := D) c x hx)
      ((checkerboardBornMovedChart c x hx D p) a).2).2 z.1 z.2 =
        ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).2.1
          (exteriorTracedEquiv c x hx z).val := by
  classical
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let q := (d.augmentedRegisterEquiv (D := D) (p := p) S).symm a
  have hLeft : ((checkerboardMovedExteriorFreshIndex (D := D) c x hx)
      ((checkerboardBornMovedChart c x hx D p) a).2).2 z.1 z.2 =
      a.2 z.1 z.2.val := rfl
  have hRight :
      ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).2.1
        (exteriorTracedEquiv c x hx z).val = q.1 z.2.val.val := rfl
  rw [hLeft, hRight]
  exact (congrArg (fun b : WickGroupedLabels c x D p ↦ b.2 z.1 z.2.val)
    ((d.augmentedRegisterEquiv (D := D) (p := p) S).apply_symm_apply a)).symm

set_option maxHeartbeats 900000 in
private theorem exteriorBathEq_iff (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a b : WickGroupedLabels c x D p) :
    let f := checkerboardGroupedChildReadoutIndex c x hx D p
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardMovedExteriorFreshIndex (D := D) c x hx
    let g := checkerboardBornMovedChart c x hx D p
    (∀ i : c.OtherTracedEdge x, (c.exposedEndpoint i.val.val).val ∉ S →
      (f.symm a).2.1 i = (f.symm b).2.1 i) ↔ (e (g a).2).2 = (e (g b).2).2 := by
  intro f S e g
  constructor
  · intro h
    funext v i
    let q := exteriorTracedEquiv c x hx ⟨v, i⟩
    exact (movedExterior_readout_traced c x hx a ⟨v, i⟩).trans
      ((h q.val q.property).trans (movedExterior_readout_traced c x hx b ⟨v, i⟩).symm)
  · intro h i hi
    let q : exteriorTraced c x := ⟨i, hi⟩
    let z := (exteriorTracedEquiv c x hx).symm q
    have hz := (exteriorTracedEquiv c x hx).apply_symm_apply q
    have ha := movedExterior_readout_traced c x hx a z
    have hb := movedExterior_readout_traced c x hx b z
    rw [hz] at ha hb
    exact ha.symm.trans ((congrFun (congrFun h z.1) z.2).trans hb)

set_option maxHeartbeats 900000 in
private theorem sharpBathEq_iff (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (a b : WickGroupedLabels c x D p) :
    let j := checkerboardJointSharpBornIndex c x hx H D p
    (∀ v : CheckerboardOldSpectator c x, v.val.val ∈ H →
      (checkerboardGroupedOldSpectatorRows c x hx a v).1 =
        (checkerboardGroupedOldSpectatorRows c x hx b v).1) ↔ (j a).1 = (j b).1 := by
  intro j
  let d := c.fullDeletion x
  constructor
  · intro h
    funext v
    let w : CheckerboardOldSpectator c x := ⟨c.beforeDeletion d x rfl v.val.val, v.val.property⟩
    change (a.1 v.val).1 = (b.1 v.val).1
    exact h w v.property
  · intro h v hv
    have hOld : v.val.val ∈ c.selectedEndpoints.erase x :=
      Eq.mp (congrArg (fun S : Finset V ↦ v.val.val ∈ S) (checkerboardSpectatorCut_endpoints c x)) v.property
    let w : WickChildSpectator c x := ⟨⟨v.val.val, fun he ↦ (Finset.mem_insert.mp he).elim
      (Finset.mem_erase.mp hOld).1 v.val.property⟩, v.property⟩
    change (a.1 w).1 = (b.1 w).1
    exact congrFun h ⟨w, hv⟩

private def registerIndicator (P : Prop) : ℂ :=
  @ite ℂ P (Classical.propDecidable P) 1 0

set_option maxHeartbeats 900000 in
/-- The extra identity bath in the actual grouped probe is precisely the
product of the old exterior identity and all sharp physical identities. -/
theorem checkerboardExteriorSharpBathEntry_eq_register (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (a b : WickGroupedLabels c x D p) :
    let e := checkerboardMovedExteriorFreshIndex (D := D) c x hx
    let g := checkerboardBornMovedChart c x hx D p
    let j := checkerboardJointSharpBornIndex c x hx H D p
    checkerboardExteriorSharpBathEntry c x hx H a b =
      registerIndicator ((j a).1 = (j b).1 ∧ (e (g a).2).2 = (e (g b).2).2) := by
  classical
  intro e g j
  let f := checkerboardGroupedChildReadoutIndex c x hx D p
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let extEq := ∀ i : c.OtherTracedEdge x, (c.exposedEndpoint i.val.val).val ∉ S →
    (f.symm a).2.1 i = (f.symm b).2.1 i
  let sharpEq := ∀ v : CheckerboardOldSpectator c x, v.val.val ∈ H →
    (checkerboardGroupedOldSpectatorRows c x hx a v).1 =
      (checkerboardGroupedOldSpectatorRows c x hx b v).1
  let chartEq := (j a).1 = (j b).1 ∧ (e (g a).2).2 = (e (g b).2).2
  change registerIndicator (extEq ∧ sharpEq) = registerIndicator chartEq
  have hBath : extEq ∧ sharpEq ↔ chartEq :=
    (and_congr (exteriorBathEq_iff c x hx a b) (sharpBathEq_iff c x hx H a b)).trans and_comm
  exact congrArg registerIndicator (propext hBath)

set_option maxHeartbeats 1000000 in
/-- The signed readout uses the same fresh and traced bath registers as
the jointly compressed Born marginal, at every grouped matrix entry. -/
theorem checkerboardGroupedChild_readRight_wick_register [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D)
    (F : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ)
    (B : Matrix (WickGroupedLabels c x D p) (WickGroupedLabels c x D p) ℂ) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let d := c.fullDeletion x
    let e := d.augmentedRegisterEquiv (D := D) (p := p) S
    let g := checkerboardBornMovedChart c x hx D p
    let jS := checkerboardJointSharpBornIndex c x hx H D p
    let moved := checkerboardMovedExteriorFreshIndex (D := D) c x hx
    let T := checkerboardChildMarginal c x hx (partialTraceRight (B.submatrix e e))
    let P : Matrix (WickGroupedLabels c x D p) (WickGroupedLabels c x D p) ℂ :=
      Matrix.of fun a b ↦
        let Ma := moved (g a).2
        let Mb := moved (g b).2
        F Ma.1 Mb.1 * registerIndicator ((jS a).1 = (jS b).1 ∧ Ma.2 = Mb.2) *
          ∏ v, checkerboardNumberedMixedProbeAt c H hD hp (checkerboardOldSpectatorParent c x v)
            (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩))
            (checkerboardGroupedOldSpectatorRows c x hx a v)
            (checkerboardGroupedOldSpectatorRows c x hx b v)
    (readRight T (indexedObservable j) * F).trace = (B * P).trace := by
  classical
  intro S d e g jS moved T P
  rw [checkerboardGroupedChild_readRight_numberedProduct c x hx H hD hp j F B]
  congr 2
  ext a b
  have ha := checkerboardMovedExteriorFreshIndex_readout_fresh c x hx a
  have hb := checkerboardMovedExteriorFreshIndex_readout_fresh c x hx b
  have hBath := checkerboardExteriorSharpBathEntry_eq_register c x hx H a b
  dsimp only at hBath
  simp only [P, g, jS, moved, Matrix.of_apply, ha, hb, hBath]

/-- The numbered Wick coefficient is the same right-register trace
operation as the native readout, with the rotated numbered probe. -/
theorem checkerboardSpectatorCoefficient_trace_pairing {I : Type*} [Fintype I]
    (es : List (FrontierHaar.Endpoint D))
    (B : Matrix (I × FrontierHaar.BoundaryIndex es) (I × FrontierHaar.BoundaryIndex es) ℂ)
    (Q : FrontierHaar.BoundarySample es) (j : FrontierHaar.BoundaryDirection es) (F : Matrix I I ℂ) :
    (checkerboardSpectatorCoefficient es B Q j * F).trace =
      (B * (F ⊗ₖ FrontierHaar.boundaryRotatedObservable es Q j)).trace :=
  (Cut.trace_tensor_observable B F (FrontierHaar.boundaryRotatedObservable es Q j)).symm

end PEPSProofs.ReadoutBorn
