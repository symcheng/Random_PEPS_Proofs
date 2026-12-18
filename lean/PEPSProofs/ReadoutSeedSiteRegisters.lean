import PEPSProofs.ReadoutSeedBoundaryRegisters

/-! Split each actual vertex's virtual input into the internal seed bonds
and that vertex's own exterior register. -/

open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

abbrev SeedInternalAt (S : Finset V) (v : SeedRemaining (G := G) S) :=
  {e : (seedCut (G := G) Sᶜ).InternalEdge // e.val.val.1 = v.val ∨ e.val.val.2 = v.val}

def seedSiteEdges (S : Finset V) (v : SeedRemaining (G := G) S) :
    IncidentEdge G v.val ≃ SeedInternalAt S v ⊕ SeedBoundaryAt S v := by
  classical
  let c := seedCut (G := G) S
  let d := seedCut (G := G) Sᶜ
  let p (e : IncidentEdge G v.val) := d.IsInternal e.val
  let eI : {e : IncidentEdge G v.val // p e} ≃ SeedInternalAt S v :=
    { toFun := fun e ↦ ⟨⟨e.val.val, e.property⟩, e.val.property⟩
      invFun := fun e ↦ ⟨⟨e.val.val, e.property⟩, e.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eB : {e : IncidentEdge G v.val // ¬p e} ≃ SeedBoundaryAt S v :=
    { toFun := fun e ↦ ⟨(seedBoundaryEquiv S).symm ⟨e.val.val,
          d.boundary_of_not_internal v e.val e.property⟩, e.val.property⟩
      invFun := fun e ↦ ⟨⟨e.val.val, e.property⟩, by
        have hb := (seedBoundaryEquiv S e.val).property
        rintro ⟨h₁, h₂⟩
        rcases hb with h | h
        · exact h₁ h.1
        · exact h₂ h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Equiv.sumCompl p).symm.trans (eI.sumCongr eB)

def seedSiteLabels (S : Finset V) (v : SeedRemaining (G := G) S) :
    SiteIndex G D v.val ≃ (SeedInternalAt S v → Fin D) × (SeedBoundaryAt S v → Fin D) :=
  (Equiv.arrowCongr (seedSiteEdges S v) (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem seedSiteLabels_cutAtSite (S : Finset V) (v : SeedRemaining (G := G) S)
    (k : (seedCut (G := G) Sᶜ).InternalEdge → Fin D)
    (b : (seedCut (G := G) S).BoundaryEdge → Fin D) :
    seedSiteLabels S v ((seedCut (G := G) Sᶜ).cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm)) =
      (fun e : SeedInternalAt S v ↦ k e.val, fun e : SeedBoundaryAt S v ↦ b e.val) := by
  apply Prod.ext
  · funext e
    let q : IncidentEdge G v.val := ⟨e.val.val, e.property⟩
    change (seedCut (G := G) Sᶜ).cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm) q = k e.val
    rw [cutAtSite, dite_eq_left e.val.property]
  · funext e
    let q : IncidentEdge G v.val := ⟨e.val.val, e.property⟩
    change (seedCut (G := G) Sᶜ).cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm) q = b e.val
    have hB := (seedBoundaryEquiv S e.val).property
    have hi : ¬(seedCut (G := G) Sᶜ).IsInternal q.val := by
      rintro ⟨h₁, h₂⟩
      rcases hB with h | h
      · exact h₁ h.1
      · exact h₂ h.2
    rw [cutAtSite, dite_eq_right hi]
    have he : (⟨q.val, (seedCut (G := G) Sᶜ).boundary_of_not_internal v q hi⟩ :
        (seedCut (G := G) Sᶜ).BoundaryEdge) = seedBoundaryEquiv S e.val := rfl
    rw [he, Function.comp_apply, Equiv.symm_apply_apply]

end PEPSProofs.ReadoutBorn
