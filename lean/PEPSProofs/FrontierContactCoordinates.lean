import PEPSProofs.FrontierContactDifference

/-! Selected-coordinate energies in the numbered contact channel order. -/

open Matrix
open scoped Matrix Kronecker

namespace PEPSProofs.FrontierFive.Cut

open Classical
open FrontierTracelessBasis (Direction numberedObservable)

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

local instance (c : Cut G) (x : V) : DecidableEq (c.OtherSelectedEdge x) := Classical.decEq _

private def contactSplitLabels (c : Cut G) (v : V) (D : ℕ) : (c.SelectedEdge → Direction D) ≃
    (c.RootSelectedEdge v → Direction D) × (c.OtherSelectedEdge v → Direction D) :=
  (Equiv.arrowCongr (c.splitSelectedDomain v).symm (Equiv.refl (Direction D))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Number contact observables by the root directions and the old spectator
directions while preserving each actual selected leg's label. -/
def contactCoordinateEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.ContactCoordinate x D ≃ (c.SelectedEdge → Direction D) :=
  (Equiv.prodCongr ((c.rootSelectedOrder x hx).arrowCongr (Equiv.refl (Direction D))) (Equiv.refl _)).trans
    (c.contactSplitLabels x D).symm

set_option maxHeartbeats 1200000 in
/-- The selected trace pairing and the numbered local-channel pairing are
the same coordinate of the same joint matrix. -/
theorem contactCoordinateLinear_eq_selected (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (q : c.ContactCoordinate x D) (M : Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ) :
    let e := (c.splitSelectedFrontier (D := D) x).symm
    c.contactCoordinateLinear x hx q (M.submatrix e e) = (M * c.selectedProduct (c.contactCoordinateEquiv x hx q)).trace := by
  intro e
  let j := c.contactCoordinateEquiv x hx q
  let a := (c.rootSelectedOrder x hx).arrowCongr (Equiv.refl (Direction D)) q.1
  let d := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl (c.OtherSelectedEdge x → Fin D))
  have hLab : c.contactSplitLabels x D j = (a,q.2) := (c.contactSplitLabels x D).apply_symm_apply _
  have hr : j ∘ c.liftRootSelection x = a := congrArg Prod.fst hLab
  have hs : j ∘ c.liftOtherSelection x = q.2 := congrArg Prod.snd hLab
  have hP : (c.selectedProduct j).submatrix e e = indexedObservable a ⊗ₖ indexedObservable q.2 := by
    rw [c.selectedProduct_at_root x j, hr, hs]
  have hNumbered : ((c.selectedProduct j).submatrix e e).submatrix d d =
      numberedObservable q.1 ⊗ₖ indexedObservable q.2 := by
    rw [hP]
    have hc : ((indexedObservable a) ⊗ₖ indexedObservable q.2).submatrix d d =
        ((indexedObservable a).submatrix (c.rootSelectedNumberingAt x hx D) (c.rootSelectedNumberingAt x hx D)) ⊗ₖ
          indexedObservable q.2 := rfl
    rw [hc, c.rootNumberedObservableAt x hx D q.1]
  rw [contactCoordinateLinear_apply]
  change (((M.submatrix e e).submatrix d d) * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace = _
  rw [← hNumbered, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv,
    Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

/-- For any parent matrix, the coordinate sum is independent of whether
the selected legs or the numbered contact channel index the readout. -/
theorem sum_contactCoordinateLinear_normSq (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (M : Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ) :
    let e := (c.splitSelectedFrontier (D := D) x).symm
    (∑ q : c.ContactCoordinate x D, Complex.normSq (c.contactCoordinateLinear x hx q (M.submatrix e e))) =
      ∑ j : c.SelectedEdge → Direction D, ‖(M * c.selectedProduct j).trace‖ ^ 2 := by
  intro e
  let E := c.contactCoordinateEquiv (D := D) x hx
  calc
    _ = ∑ q : c.ContactCoordinate x D, ‖(M * c.selectedProduct (E q)).trace‖ ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have h := c.contactCoordinateLinear_eq_selected x hx q M
      change c.contactCoordinateLinear x hx q (M.submatrix e e) = (M * c.selectedProduct (E q)).trace at h
      rw [h, Complex.normSq_eq_norm_sq]
    _ = _ := E.sum_comp (fun j => ‖(M * c.selectedProduct j).trace‖ ^ 2)

set_option maxHeartbeats 850000 in
/-- The squared projected parent difference is the sum of the numbered
contact difference coordinates. -/
theorem observedErrorAt_eq_contactCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) :
    let e := (c.splitSelectedFrontier (D := D) x).symm
    let Y := fun W => (c.selectedState A W).submatrix e e
    c.observedErrorAt A U U' = ∑ q : c.ContactCoordinate x D, Complex.normSq
      (c.contactCoordinateLinear x hx q (Y U' - Y U)) := by
  intro e Y
  let M := c.selectedState A U' - c.selectedState A U
  have hSub : Y U' - Y U = M.submatrix e e := by
    ext i j
    simp only [Y, M, Matrix.submatrix_apply, Matrix.sub_apply]
  rw [hSub]
  exact (c.sum_contactCoordinateLinear_normSq x hx M).symm

/-- The single-profile output energy is the same numbered coordinate sum
used by the scalar correction term. -/
theorem observedProfileEnergy_eq_contactCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    let e := (c.splitSelectedFrontier (D := D) x).symm
    c.observedProfileEnergy A U = ∑ q : c.ContactCoordinate x D, Complex.normSq
      (c.contactCoordinateLinear x hx q ((c.selectedState A U).submatrix e e)) :=
  (c.sum_contactCoordinateLinear_normSq x hx (c.selectedState A U)).symm

end

end PEPSProofs.FrontierFive.Cut
