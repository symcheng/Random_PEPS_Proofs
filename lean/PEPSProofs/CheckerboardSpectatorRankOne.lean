import PEPSProofs.CheckerboardSpectatorGeometry

/-! Exact compression of the redundant physical register at a sharp spectator. -/

open Matrix
open scoped Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Move just one physical spectator label to its own factor. -/
def checkerboardSeparatePhysical (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) (D p : ℕ) :
    Fin p × ((c.BoundaryEdge → Fin D) × ({w : c.AugmentedSite S // w ≠ v} → Fin p)) ≃
      (c.BoundaryEdge → Fin D) × c.AugmentedRows S p :=
  let f := Equiv.piSplitAt v (fun _ : c.AugmentedSite S ↦ Fin p)
  { toFun := fun q ↦ (q.2.1, f.symm (q.1, q.2.2))
    invFun := fun q ↦ ((f q.2).1, q.1, (f q.2).2)
    left_inv := by intro q; dsimp only; rw [Equiv.apply_symm_apply]
    right_inv := by intro q; dsimp only; rw [Prod.eta, Equiv.symm_apply_apply] }

private theorem splitAt_update {ι : Type*} [DecidableEq ι] [NeZero p]
    (v : ι) (a : {w : ι // w ≠ v} → Fin p) (s : Fin p) :
    let f := Equiv.piSplitAt v (fun _ : ι ↦ Fin p)
    Function.update (f.symm (0, a)) v s = f.symm (s, a) := by
  intro f
  funext w
  by_cases hw : w = v
  · subst w
    simp only [Function.update_self, f, Equiv.piSplitAt_symm_apply, dite_true]
  · simp only [Function.update_of_ne hw, f, Equiv.piSplitAt_symm_apply, dite_eq_right hw]

set_option maxHeartbeats 800000 in
/-- The true augmented Born state factors as a one-dimensional physical
state at a sharp spectator and the compressed remaining matrix. The latter
is obtained by physically tracing the redundant register. -/
theorem checkerboardAugmentedState_sharpPhysical_rankOne [NeZero p]
    (c : Cut G) (A : SiteRows G D p) (H U S : Finset V) (h : H → Fin p)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ H) :
    let e := checkerboardSeparatePhysical c S v D p
    let B := (c.augmentedState (bornDefectRows A H h) U S).submatrix e e
    B = checkerboardRepeatedPhysicalProjection p ⊗ₖ partialTraceLeft B := by
  classical
  intro e B
  refine checkerboardRepeatedPhysical_rankOne B ?_
  intro s t i j
  let f := Equiv.piSplitAt v (fun _ : c.AugmentedSite S ↦ Fin p)
  change c.augmentedState (bornDefectRows A H h) U S (i.1, f.symm (s, i.2)) (j.1, f.symm (t, j.2)) =
    c.augmentedState (bornDefectRows A H h) U S (i.1, f.symm (0, i.2)) (j.1, f.symm (0, j.2))
  calc
    _ = c.augmentedState (bornDefectRows A H h) U S
        (i.1, Function.update (f.symm (0, i.2)) v s)
        (j.1, Function.update (f.symm (0, j.2)) v t) :=
      congrArg₂ (fun u w ↦ c.augmentedState (bornDefectRows A H h) U S (i.1, u) (j.1, w))
        (splitAt_update v i.2 s).symm (splitAt_update v j.2 t).symm
    _ = _ := checkerboardAugmentedState_updateBornPhysical c A H U S h v hv
      (i.1, f.symm (0, i.2)) (j.1, f.symm (0, j.2)) s t

end PEPSProofs.ReadoutBorn
