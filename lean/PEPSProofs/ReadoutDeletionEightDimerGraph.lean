import PEPSProofs.ReadoutSeedGraphSplit

/-! The native cut of an adjacent pair has exactly one internal bond;
every other leg belongs to one endpoint's exterior group. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two adjacent graph vertices forming a dimer. -/
structure ReadoutGraphDimer (G : SimpleGraph V) where
  left : V
  right : V
  adjacent : G.Adj left right

namespace ReadoutGraphDimer

def sites (P : ReadoutGraphDimer G) : Finset V := {P.left, P.right}

def bond (P : ReadoutGraphDimer G) : Edge G := Edge.ofAdj P.adjacent

abbrev outside (P : ReadoutGraphDimer G) := seedCut (G := G) P.sites

abbrev inside (P : ReadoutGraphDimer G) := seedCut (G := G) P.sitesᶜ

omit [DecidableRel G.Adj] in
private theorem internal_iff_eq_bond (P : ReadoutGraphDimer G) (e : Edge G) :
    P.inside.IsInternal e ↔ e = P.bond := by
  constructor
  · intro h
    change e.val.1 ∉ P.sitesᶜ ∧ e.val.2 ∉ P.sitesᶜ at h
    simp only [Finset.mem_compl, not_not] at h
    have hLeft : e.val.1 = P.left ∨ e.val.1 = P.right := by
      simpa only [sites, Finset.mem_insert, Finset.mem_singleton] using h.1
    have hRight : e.val.2 = P.left ∨ e.val.2 = P.right := by
      simpa only [sites, Finset.mem_insert, Finset.mem_singleton] using h.2
    rcases hLeft with hl | hl <;> rcases hRight with hr | hr
    · exact ((G.ne_of_adj e.property.2) (hl.trans hr.symm)).elim
    · exact (Edge.ofAdj_eq_of_endpoints P.adjacent e (Or.inl ⟨hl.symm, hr.symm⟩)).symm
    · exact (Edge.ofAdj_eq_of_endpoints P.adjacent e (Or.inr ⟨hr.symm, hl.symm⟩)).symm
    · exact ((G.ne_of_adj e.property.2) (hl.trans hr.symm)).elim
  · rintro rfl
    rcases Edge.ofAdj_endpoints P.adjacent with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [IsInternal, inside, seedCut, sites, bond, h₁, h₂]

/-- The sole internal label is the actual dimer bond. -/
def internalEdgeEquiv (P : ReadoutGraphDimer G) : PUnit.{1} ≃ P.inside.InternalEdge where
  toFun _ := ⟨P.bond, (P.internal_iff_eq_bond _).mpr rfl⟩
  invFun _ := PUnit.unit
  left_inv u := by cases u; rfl
  right_inv e := Subtype.ext ((P.internal_iff_eq_bond _).mp e.property).symm

/-- The graph normalization contributes one power of the bond
dimension on deletion of an adjacent pair. -/
theorem internalEdge_card (P : ReadoutGraphDimer G) : Fintype.card P.inside.InternalEdge = 1 := by
  rw [← Fintype.card_congr P.internalEdgeEquiv]
  rfl

/-- Exterior legs on one endpoint of the dimer. -/
abbrev ExteriorLeg (P : ReadoutGraphDimer G) (v : P.sites) :=
  {e : IncidentEdge G v.val // e.val ≠ P.bond}

/-- The endpoint's exterior legs are precisely the cut edges at that
endpoint, with the same bond labels. -/
def exteriorLegEquiv (P : ReadoutGraphDimer G) (v : P.sites) :
    P.ExteriorLeg v ≃ {e : P.outside.BoundaryEdge // e.val.val.1 = v.val ∨ e.val.val.2 = v.val} where
  toFun e :=
    let u : P.inside.Remaining := ⟨v.val, by simp [inside, seedCut, v.property]⟩
    let f : IncidentEdge G u.val := e.val
    have h : ¬ P.inside.IsInternal f.val := fun h ↦ e.property ((P.internal_iff_eq_bond _).mp h)
    let g := (seedBoundaryEquiv (G := G) P.sites).symm
      (⟨f.val, P.inside.boundary_of_not_internal u f h⟩ : P.inside.BoundaryEdge)
    ⟨g, e.val.property⟩
  invFun e :=
    ⟨⟨e.val.val, e.property⟩, fun h ↦ by
      have hi := (P.internal_iff_eq_bond _).mpr h
      rcases e.val.property with hl | hr
      · exact (Finset.mem_compl.mp (Finset.mem_compl.mpr hl.2)) (by simpa [inside, seedCut] using hi.2)
      · exact (Finset.mem_compl.mp (Finset.mem_compl.mpr hr.1)) (by simpa [inside, seedCut] using hi.1)⟩
  left_inv e := by rfl
  right_inv e := by rfl

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn
