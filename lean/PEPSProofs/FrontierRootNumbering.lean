import PEPSProofs.FrontierSelectedChannel
import PEPSProofs.FrontierEndpointGaussian
import PEPSProofs.FrontierInitialBound

/-! Number the actual selected Gaussian root and its physical-and-virtual bath. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped Matrix

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private def rootExposedEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.RootOpenEdge x ≃ c.ExposedAt ⟨x, hx⟩ :=
  Equiv.subtypeEquivRight fun e => ⟨c.exposedEndpoint_eq_of_incident ⟨x,hx⟩ e,
    fun h => (congrArg (fun v : c.Remaining => AtVertex v.val e.val) h).mp (c.exposedEndpoint_incident e)⟩

def freshContractedEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.FreshEdge x ≃ c.ContractedAt ⟨x, hx⟩ where
  toFun e := ⟨⟨e.val.val, e.property⟩, e.val.property⟩
  invFun e := ⟨⟨e.val.val, e.property⟩, e.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reorder the active root channel rows, including the traced legs and its
physical label, into the actual Gaussian endpoint sample. -/
def selectedRootSampleIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (((c.RootSelectedEdge x → Fin D) × ((c.RootTracedEdge x → Fin D) × Fin p)) ×
      (c.FreshEdge x → Fin D)) ≃ c.EndpointRows ⟨x,hx⟩ D p × c.EndpointColumns ⟨x,hx⟩ D :=
  ((((Equiv.prodAssoc _ _ _).symm.trans ((c.splitRootSelection x).symm.prodCongr (Equiv.refl _))).trans
      (Equiv.prodComm _ _)).trans ((Equiv.refl _).prodCongr
        ((c.rootExposedEquiv x hx).arrowCongr (Equiv.refl _)))).prodCongr
    ((c.freshContractedEquiv x hx).arrowCongr (Equiv.refl _))

omit [Fintype V] in
private theorem rootLocalLabels_mapping [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (b : c.RootOpenEdge x → Fin D) (f : c.FreshEdge x → Fin D) :
    c.localIndexEquiv ⟨x,hx⟩ (c.rootLocalLabels x hx b f) =
      (((c.freshContractedEquiv x hx).arrowCongr (Equiv.refl (Fin D))) f,
        ((c.rootExposedEquiv x hx).arrowCongr (Equiv.refl (Fin D))) b) := by
  let η : c.InternalEdge → Fin D := fun e => if h : AtVertex x e.val then f ⟨e,h⟩ else 0
  let q := (c.splitParentBoundary x).symm (b, fun _ => (0 : Fin D))
  have hLocal : c.cutAtSite ⟨x,hx⟩ η q = c.rootLocalLabels x hx b f := by
    funext e
    by_cases h : c.IsInternal e.val
    · simp only [cutAtSite, rootLocalLabels, dite_eq_left h, η, dite_eq_left e.property]
    · simp only [cutAtSite, rootLocalLabels, dite_eq_right h, q, splitParentBoundary,
        Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left e.property]
  rw [← hLocal, c.localIndexEquiv_cutAtSite]
  apply Prod.ext
  · funext i
    have hi : AtVertex x i.val.val := i.val.property
    simp only [η, dite_eq_left hi]
    rfl
  · funext i
    have hi : AtVertex x i.val.val :=
      (congrArg (fun v : c.Remaining => AtVertex v.val i.val.val) i.property).mp (c.exposedEndpoint_incident i.val)
    simp only [q, splitParentBoundary, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hi]
    rfl

/-- The local channel reads the same regrouped Gaussian sample as the
deletion estimate. The root normalization is precisely `1/sqrt(p)`. -/
theorem selectedRootRows_gaussian_coordinate [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p)
    (r : (c.RootSelectedEdge x → Fin D) × ((c.RootTracedEdge x → Fin D) × Fin p))
    (i : c.FreshEdge x → Fin D) :
    c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z)) r i =
      (↑(Real.sqrt p) : ℂ)⁻¹ * coordinate (c.selectedRootSampleIndex x hx (r, i))
        (c.endpointSampleIsometry ⟨x,hx⟩ (z x)) := by
  let v : c.Remaining := ⟨x,hx⟩
  let b := (c.splitRootSelection x).symm (r.1, r.2.1)
  have hIndex : (c.endpointSampleIndex v) (r.2.2, Fintype.equivFin _ (c.rootLocalLabels x hx b i)) =
      c.selectedRootSampleIndex x hx (r, i) := by
    change (c.endpointMatrixIndex v) (r.2.2, (Fintype.equivFin _).symm
      (Fintype.equivFin _ (c.rootLocalLabels x hx b i))) = _
    rw [Equiv.symm_apply_apply]
    change ((r.2.2, (c.localIndexEquiv ⟨x,hx⟩ (c.rootLocalLabels x hx b i)).2),
      (c.localIndexEquiv ⟨x,hx⟩ (c.rootLocalLabels x hx b i)).1) = _
    rw [c.rootLocalLabels_mapping]
    rfl
  rw [c.endpointSample_coordinate, ← hIndex, Equiv.symm_apply_apply]
  rfl

/-- The exposed selected legs in graph channel order correspond to the
selected endpoint legs used to form its local profile. -/
def rootSelectedOrder (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    Fin (c.profile x).1 ≃ c.RootSelectedEdge x :=
  (c.selectedLabelOrder ⟨x,hx⟩).trans ((c.rootExposedEquiv x hx).subtypeEquiv (fun _ => Iff.rfl)).symm

/-- Number the actual root virtual output in the same order as the product
observables of the Gaussian contraction. -/
def rootSelectedNumberingAt (c : Cut G) (x : V) (hx : x ∉ c.removed) (D : ℕ) :
    Fin (D ^ (c.profile x).1) ≃ (c.RootSelectedEdge x → Fin D) :=
  ((finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).trans
    (Fintype.equivFin (Fin (c.profile x).1 → Fin D)).symm).trans
      ((c.rootSelectedOrder x hx).arrowCongr (Equiv.refl (Fin D)))

/-- Number the physical-and-traced bath with exactly `p * D^c` rows. -/
def rootBathNumberingAt (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :
    Fin (p * D ^ (c.profile x).2) ≃ ((c.RootTracedEdge x → Fin D) × Fin p) := by
  classical
  let e : c.RootTracedEdge x ≃ c.ExposedTraced ⟨x,hx⟩ :=
    (c.rootExposedEquiv x hx).subtypeEquiv (fun _ => Iff.rfl)
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_congr e, c.card_exposedTraced, Nat.mul_comm])

open FrontierTracelessBasis in
/-- A selected root product observable in graph order is the numbered
product observable used by the Gaussian and Haar estimates. -/
theorem rootNumberedObservableAt (c : Cut G) (x : V) (hx : x ∉ c.removed) (D : ℕ)
    (j : Fin (c.profile x).1 → Direction D) :
    (indexedObservable ((c.rootSelectedOrder x hx).arrowCongr (Equiv.refl (Direction D)) j)).submatrix
      (c.rootSelectedNumberingAt x hx D) (c.rootSelectedNumberingAt x hx D) = numberedObservable j := by
  simp only [rootSelectedNumberingAt, numberedObservable, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
    indexedObservable_submatrix]
  rfl

def rootSelectedNumbering (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    Fin (5 ^ (c.profile x).1) ≃ (c.RootSelectedEdge x → Fin 5) :=
  c.rootSelectedNumberingAt x hx 5

def rootBathNumbering (c : Cut G) (x : V) (hx : x ∉ c.removed) (p : ℕ) :
    Fin (p * 5 ^ (c.profile x).2) ≃ ((c.RootTracedEdge x → Fin 5) × Fin p) :=
  c.rootBathNumberingAt x hx 5 p

open FrontierFiveBasis in
theorem rootNumberedObservable (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (j : Fin (c.profile x).1 → Direction) :
    (indexedObservable ((c.rootSelectedOrder x hx).arrowCongr (Equiv.refl Direction) j)).submatrix
      (c.rootSelectedNumbering x hx) (c.rootSelectedNumbering x hx) = numberedObservable j :=
  c.rootNumberedObservableAt x hx 5 j

end

end PEPSProofs.FrontierFive.Cut
