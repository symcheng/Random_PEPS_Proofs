import PEPSProofs.ReadoutSeedVertexTriple
import PEPSProofs.ReadoutSeedSiteRegisters
import PEPSProofs.ReadoutSeedPathEdges

/-! The endpoint input registers carry one bond and the middle register
carries both bonds in path order. -/

open ManyBody (Edge)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

structure SeedGraphPath where
  a : V
  b : V
  c : V
  ab : G.Adj a b
  bc : G.Adj b c
  ac_ne : a ≠ c
  ca_not_adj : ¬G.Adj c a

namespace SeedGraphPath

abbrev sites (P : SeedGraphPath (G := G)) : Finset V := {P.a, P.b, P.c}

def vertex (P : SeedGraphPath (G := G)) : Fin 3 ≃ SeedRemaining (G := G) P.sites :=
  seedVertexTriple P.a P.b P.c (G.ne_of_adj P.ab) P.ac_ne (G.ne_of_adj P.bc)

def bond (P : SeedGraphPath (G := G)) : Fin 2 ≃ (seedCut (G := G) P.sitesᶜ).InternalEdge :=
  seedPath_internalEdgeEquiv P.a P.b P.c P.ab P.bc P.ac_ne P.ca_not_adj

omit [DecidableRel G.Adj] in
theorem bond_zero (P : SeedGraphPath (G := G)) : (P.bond 0).val = Edge.ofAdj P.ab := rfl
omit [DecidableRel G.Adj] in
theorem bond_one (P : SeedGraphPath (G := G)) : (P.bond 1).val = Edge.ofAdj P.bc := rfl

def leftBond (P : SeedGraphPath (G := G)) : SeedInternalAt P.sites (P.vertex 0) :=
  ⟨P.bond 0, by
    change (P.bond 0).val.val.1 = P.a ∨ (P.bond 0).val.val.2 = P.a
    rw [P.bond_zero]
    rcases Edge.ofAdj_endpoints P.ab with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2⟩

def rightBond (P : SeedGraphPath (G := G)) : SeedInternalAt P.sites (P.vertex 2) :=
  ⟨P.bond 1, by
    change (P.bond 1).val.val.1 = P.c ∨ (P.bond 1).val.val.2 = P.c
    rw [P.bond_one]
    rcases Edge.ofAdj_endpoints P.bc with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1⟩

omit [DecidableRel G.Adj] in
theorem leftBond_unique (P : SeedGraphPath (G := G)) (e : SeedInternalAt P.sites (P.vertex 0)) :
    e = P.leftBond := by
  obtain ⟨i, hi⟩ := P.bond.surjective e.val
  fin_cases i
  · exact Subtype.ext hi.symm
  · have h := e.property
    change e.val.val.val.1 = P.a ∨ e.val.val.val.2 = P.a at h
    change P.bond 1 = e.val at hi
    rw [← hi, P.bond_one] at h
    rcases Edge.ofAdj_endpoints P.bc with ho | ho
    · rw [ho.1, ho.2] at h
      exact (h.elim (fun h ↦ (G.ne_of_adj P.ab) h.symm) (fun h ↦ P.ac_ne h.symm)).elim
    · rw [ho.1, ho.2] at h
      exact (h.elim (fun h ↦ P.ac_ne h.symm) (fun h ↦ (G.ne_of_adj P.ab) h.symm)).elim

omit [DecidableRel G.Adj] in
theorem rightBond_unique (P : SeedGraphPath (G := G)) (e : SeedInternalAt P.sites (P.vertex 2)) :
    e = P.rightBond := by
  obtain ⟨i, hi⟩ := P.bond.surjective e.val
  fin_cases i
  · have h := e.property
    change e.val.val.val.1 = P.c ∨ e.val.val.val.2 = P.c at h
    change P.bond 0 = e.val at hi
    rw [← hi, P.bond_zero] at h
    rcases Edge.ofAdj_endpoints P.ab with ho | ho
    · rw [ho.1, ho.2] at h
      exact (h.elim P.ac_ne (G.ne_of_adj P.bc)).elim
    · rw [ho.1, ho.2] at h
      exact (h.elim (G.ne_of_adj P.bc) P.ac_ne).elim
  · exact Subtype.ext hi.symm

def centerBond (P : SeedGraphPath (G := G)) : Fin 2 ≃ SeedInternalAt P.sites (P.vertex 1) where
  toFun i := ⟨P.bond i, by
    change (P.bond i).val.val.1 = P.b ∨ (P.bond i).val.val.2 = P.b
    fin_cases i
    · change (P.bond 0).val.val.1 = P.b ∨ (P.bond 0).val.val.2 = P.b
      rw [P.bond_zero]
      rcases Edge.ofAdj_endpoints P.ab with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    · change (P.bond 1).val.val.1 = P.b ∨ (P.bond 1).val.val.2 = P.b
      rw [P.bond_one]
      rcases Edge.ofAdj_endpoints P.bc with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2⟩
  invFun e := P.bond.symm e.val
  left_inv i := P.bond.symm_apply_apply i
  right_inv e := Subtype.ext (P.bond.apply_symm_apply e.val)

def leftLabels (P : SeedGraphPath (G := G)) (D : ℕ) : (SeedInternalAt P.sites (P.vertex 0) → Fin D) ≃ Fin D where
  toFun f := f P.leftBond
  invFun i := fun _ ↦ i
  left_inv f := funext fun e ↦ congrArg f (P.leftBond_unique e).symm
  right_inv _ := rfl

def rightLabels (P : SeedGraphPath (G := G)) (D : ℕ) : (SeedInternalAt P.sites (P.vertex 2) → Fin D) ≃ Fin D where
  toFun f := f P.rightBond
  invFun i := fun _ ↦ i
  left_inv f := funext fun e ↦ congrArg f (P.rightBond_unique e).symm
  right_inv _ := rfl

def centerLabels (P : SeedGraphPath (G := G)) (D : ℕ) :
    (SeedInternalAt P.sites (P.vertex 1) → Fin D) ≃ Fin D × Fin D :=
  ((Equiv.arrowCongr P.centerBond.symm (Equiv.refl _)).trans (piFinTwoEquiv _))

def bondLabels (P : SeedGraphPath (G := G)) (D : ℕ) :
    ((seedCut (G := G) P.sitesᶜ).InternalEdge → Fin D) ≃ Fin D × Fin D :=
  ((Equiv.arrowCongr P.bond.symm (Equiv.refl _)).trans (piFinTwoEquiv _))

omit [DecidableRel G.Adj] in
theorem leftLabels_apply_global (P : SeedGraphPath (G := G)) {D : ℕ}
    (k : (seedCut (G := G) P.sitesᶜ).InternalEdge → Fin D) :
    P.leftLabels D (fun e ↦ k e.val) = (P.bondLabels D k).1 := by
  change k (P.bond 0) = k (P.bond.symm.symm 0)
  rfl

omit [DecidableRel G.Adj] in
theorem rightLabels_apply_global (P : SeedGraphPath (G := G)) {D : ℕ}
    (k : (seedCut (G := G) P.sitesᶜ).InternalEdge → Fin D) :
    P.rightLabels D (fun e ↦ k e.val) = (P.bondLabels D k).2 := by
  change k (P.bond 1) = k (P.bond.symm.symm 1)
  rfl

omit [DecidableRel G.Adj] in
theorem centerLabels_apply_global (P : SeedGraphPath (G := G)) {D : ℕ}
    (k : (seedCut (G := G) P.sitesᶜ).InternalEdge → Fin D) :
    P.centerLabels D (fun e ↦ k e.val) = P.bondLabels D k := rfl

end SeedGraphPath

end PEPSProofs.ReadoutBorn
