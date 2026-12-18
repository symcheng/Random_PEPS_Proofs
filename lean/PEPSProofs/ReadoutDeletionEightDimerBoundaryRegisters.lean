import PEPSProofs.ReadoutDeletionEightDimerRegisters
import PEPSProofs.ReadoutDeletionEightDimerBoundaryState

/-! Closed and open exterior labels on the actual adjacent cut are
split into their original endpoint registers. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

private def subtypeSigmaEquiv {I : Type*} {B : I → Type*} (p : (Σ i, B i) → Prop) :
    {x // p x} ≃ Σ i, {x : B i // p ⟨i, x⟩} where
  toFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  invFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The selected exterior edges at one endpoint retain their original
graph labels. -/
abbrev RestrictedEndpointBoundary (P : ReadoutGraphDimer G) (i : Fin 2)
    (p : P.outside.BoundaryEdge → Prop) :=
  {e : SeedBoundaryAt P.sites (P.vertex i) // p e.val}

def restrictedBoundaryLabelEquiv (P : ReadoutGraphDimer G) (p : P.outside.BoundaryEdge → Prop)
    (D : ℕ) :
    ({e : P.outside.BoundaryEdge // p e} → Fin D) ≃
      (P.RestrictedEndpointBoundary 0 p → Fin D) × (P.RestrictedEndpointBoundary 1 p → Fin D) := by
  let g : P.outside.BoundaryEdge ≃ Σ v : SeedRemaining (G := G) P.sites, SeedBoundaryAt P.sites v :=
    seedBoundaryGroup (G := G) P.sites
  let h : {e : P.outside.BoundaryEdge // p e} ≃ Σ v : SeedRemaining (G := G) P.sites,
      {e : SeedBoundaryAt P.sites v // p e.val} :=
    (Equiv.subtypeEquiv g (fun e ↦ show p e ↔ p (g e).2.val from Iff.rfl)).trans
      (subtypeSigmaEquiv (I := SeedRemaining (G := G) P.sites) (B := SeedBoundaryAt P.sites)
        (fun e ↦ p e.2.val))
  let h' : {e : P.outside.BoundaryEdge // p e} ≃ Σ i : Fin 2, P.RestrictedEndpointBoundary i p :=
    h.trans (Equiv.sigmaCongrLeft' P.vertex.symm)
  exact (Equiv.arrowCongr h' (Equiv.refl _)).trans
    ((Equiv.piCurry (fun (i : Fin 2) (_ : P.RestrictedEndpointBoundary i p) ↦ Fin D)).trans (piFinTwoEquiv _))

omit [DecidableRel G.Adj] in
/-- The coordinates in a selected endpoint register come from the
same native global closed or open labels. -/
theorem restrictedBoundaryLabelEquiv_apply (P : ReadoutGraphDimer G)
    (p : P.outside.BoundaryEdge → Prop) (D : ℕ) (b : {e : P.outside.BoundaryEdge // p e} → Fin D) :
    P.restrictedBoundaryLabelEquiv p D b =
      (fun e ↦ b ⟨e.val.val, e.property⟩, fun e ↦ b ⟨e.val.val, e.property⟩) := by
  rfl

omit [DecidableRel G.Adj] in
/-- The open and closed classifications commute with the split by
endpoint, preserving each boundary label pointwise. -/
theorem boundaryPairLabels_restrict (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (D : ℕ) (b : P.outside.BoundaryEdge → Fin D) :
    let all := P.boundaryPairLabels D b
    let cs := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∈ S) D ((splitDimerBoundary S D b).1)
    let os := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∉ S) D ((splitDimerBoundary S D b).2)
    all =
      ((Equiv.piEquivPiSubtypeProd (fun e : SeedBoundaryAt P.sites (P.vertex 0) ↦ e.val ∈ S)
        (fun _ ↦ Fin D)).symm (cs.1, os.1),
       (Equiv.piEquivPiSubtypeProd (fun e : SeedBoundaryAt P.sites (P.vertex 1) ↦ e.val ∈ S)
        (fun _ ↦ Fin D)).symm (cs.2, os.2)) := by
  dsimp only
  rw [P.restrictedBoundaryLabelEquiv_apply, P.restrictedBoundaryLabelEquiv_apply]
  apply Prod.ext
  · funext e
    change b e.val = _
    by_cases h : e.val ∈ S <;> simp [Equiv.piEquivPiSubtypeProd, h, splitDimerBoundary]
  · funext e
    change b e.val = _
    by_cases h : e.val ∈ S <;> simp [Equiv.piEquivPiSubtypeProd, h, splitDimerBoundary]

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn
