import PEPSProofs.ReadoutSeedGraphSplit

/-! Group the exposed virtual register of the seed by the unique seed
vertex touched by each bond. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

abbrev SeedRemaining (S : Finset V) := (seedCut (G := G) Sᶜ).Remaining

abbrev SeedBoundaryAt (S : Finset V) (v : SeedRemaining (G := G) S) :=
  {e : (seedCut (G := G) S).BoundaryEdge // e.val.val.1 = v.val ∨ e.val.val.2 = v.val}

def seedBoundaryVertex (S : Finset V) (e : (seedCut (G := G) S).BoundaryEdge) :
    SeedRemaining (G := G) S :=
  if h : e.val.val.1 ∈ S then ⟨e.val.val.1, by simpa [seedCut] using h⟩
  else ⟨e.val.val.2, by
    rcases e.property with hL | hR
    · exact (h hL.1).elim
    · simpa [seedCut] using hR.2⟩

omit [DecidableRel G.Adj] in
theorem seedBoundaryVertex_incident (S : Finset V) (e : (seedCut (G := G) S).BoundaryEdge) :
    e.val.val.1 = (seedBoundaryVertex S e).val ∨
      e.val.val.2 = (seedBoundaryVertex S e).val := by
  unfold seedBoundaryVertex
  split <;> simp

omit [DecidableRel G.Adj] in
theorem seedBoundaryVertex_eq (S : Finset V) (v : SeedRemaining (G := G) S)
    (e : SeedBoundaryAt S v) : seedBoundaryVertex S e.val = v := by
  have hv : v.val ∈ S := by simpa [seedCut] using v.property
  unfold seedBoundaryVertex
  split
  · rename_i h₁
    apply Subtype.ext
    rcases e.property with hL | hR
    · exact hL
    · rcases e.val.property with h | h
      · exact (h.2 (hR.symm ▸ hv)).elim
      · exact (h.1 h₁).elim
  · rename_i h₁
    apply Subtype.ext
    rcases e.property with hL | hR
    · exact (h₁ (hL.symm ▸ hv)).elim
    · exact hR

omit [DecidableRel G.Adj] in
private theorem seedBoundaryAt_heq {S : Finset V} {a b : SeedRemaining (G := G) S}
    (hab : a = b) (e : SeedBoundaryAt S a) (f : SeedBoundaryAt S b) (h : e.val = f.val) : HEq e f := by
  subst b
  exact heq_of_eq (Subtype.ext h)

/-- Each exposed bond belongs to the exterior register of exactly one seed
vertex, with the actual graph labels preserved. -/
def seedBoundaryGroup (S : Finset V) :
    (seedCut (G := G) S).BoundaryEdge ≃ Σ v : SeedRemaining (G := G) S, SeedBoundaryAt S v where
  toFun e := ⟨seedBoundaryVertex S e, e, seedBoundaryVertex_incident S e⟩
  invFun e := e.2.val
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨v, e⟩
    have hv := seedBoundaryVertex_eq S v e
    refine Sigma.ext hv ?_
    exact seedBoundaryAt_heq hv _ _ rfl

/-- Native boundary configurations are the dependent product of the
separate site's exposed configurations. -/
def seedBoundaryGroupLabels (S : Finset V) : ((seedCut (G := G) S).BoundaryEdge → Fin D) ≃
    ((v : SeedRemaining (G := G) S) → SeedBoundaryAt S v → Fin D) :=
  (Equiv.arrowCongr (seedBoundaryGroup S) (Equiv.refl _)).trans
    (Equiv.piCurry (fun _ _ ↦ Fin D))

end PEPSProofs.ReadoutBorn
