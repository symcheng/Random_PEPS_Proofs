import PEPSProofs.FrontierGraphCut

/-! Split the native PEPS bond labels into the seed's internal bonds, the
exterior's internal bonds, and the labels joining the two. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def seedCut (S : Finset V) : FrontierFive.Cut G :=
  ⟨S, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

def seedBoundaryEquiv (S : Finset V) :
    (seedCut (G := G) S).BoundaryEdge ≃ (seedCut (G := G) Sᶜ).BoundaryEdge :=
  Equiv.subtypeEquivRight fun e ↦ by
    simp only [IsBoundary, seedCut, Finset.mem_compl, not_not]
    exact or_comm

def seedEdgeSplit (S : Finset V) : Edge G ≃
    (seedCut (G := G) S).BoundaryEdge ⊕
      ((seedCut (G := G) Sᶜ).InternalEdge ⊕ (seedCut (G := G) S).InternalEdge) := by
  classical
  let c := seedCut (G := G) S
  let d := seedCut (G := G) Sᶜ
  let e₀ := (Equiv.sumCompl (c.IsBoundary : Edge G → Prop)).symm
  let e₁ := (Equiv.sumCompl (fun e : {e : Edge G // ¬ c.IsBoundary e} ↦ d.IsInternal e.val)).symm
  let e₂ : {e : {e : Edge G // ¬ c.IsBoundary e} // d.IsInternal e.val} ≃ d.InternalEdge :=
    { toFun := fun e ↦ ⟨e.val.val, e.property⟩
      invFun := fun e ↦ ⟨⟨e.val, by
        have h := e.property
        simp only [IsInternal, d, seedCut, Finset.mem_compl, not_not] at h
        simp [IsBoundary, c, seedCut, h.1, h.2]⟩, e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₃ : {e : {e : Edge G // ¬ c.IsBoundary e} // ¬ d.IsInternal e.val} ≃ c.InternalEdge :=
    { toFun := fun e ↦ ⟨e.val.val, by
        have hb := e.val.property
        have hi := e.property
        have H₁ : e.val.val.val.1 ∉ S := by
          intro hx
          have hy : e.val.val.val.2 ∈ S := of_not_not fun h ↦ hb (Or.inl ⟨hx, h⟩)
          exact hi (by simpa [IsInternal, d, seedCut] using And.intro hx hy)
        have H₂ : e.val.val.val.2 ∉ S := by
          intro hy
          exact hb (Or.inr ⟨H₁, hy⟩)
        exact ⟨H₁, H₂⟩⟩
      invFun := fun e ↦ ⟨⟨e.val, by
        have h : e.val.val.1 ∉ S ∧ e.val.val.2 ∉ S := e.property
        rintro (hB | hB)
        · exact h.1 hB.1
        · exact h.2 hB.2⟩, by
        have h : e.val.val.1 ∉ S ∧ e.val.val.2 ∉ S := e.property
        have h₁ : e.val.val.1 ∈ Sᶜ := Finset.mem_compl.mpr h.1
        exact fun hD ↦ hD.1 h₁⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e₀.trans ((Equiv.refl _).sumCongr (e₁.trans (e₂.sumCongr e₃)))

omit [DecidableRel G.Adj] in
theorem seedEdgeSplit_symm_boundary (S : Finset V) (e : (seedCut (G := G) S).BoundaryEdge) :
    (seedEdgeSplit S).symm (.inl e) = e.val := rfl

omit [DecidableRel G.Adj] in
theorem seedEdgeSplit_symm_seed (S : Finset V) (e : (seedCut (G := G) Sᶜ).InternalEdge) :
    (seedEdgeSplit S).symm (.inr (.inl e)) = e.val := rfl

omit [DecidableRel G.Adj] in
theorem seedEdgeSplit_symm_exterior (S : Finset V) (e : (seedCut (G := G) S).InternalEdge) :
    (seedEdgeSplit S).symm (.inr (.inr e)) = e.val := rfl

end PEPSProofs.ReadoutBorn
