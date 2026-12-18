import PEPSProofs.CheckerboardSevenSpliceRegion

/-! External indices of two disjoint regions are kept separate from their common bonds. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}

abbrev Seam (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) :=
  RegionJoiningEdge (Γ := G) R S

abbrev SeamLabels (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (D : ℕ) :=
  Seam G R S → Fin D

abbrev Cross (R S : Finset V) (e : Edge G) :=
  (e.val.1 ∈ R ∪ S ∧ e.val.2 ∈ R ∪ S) ∧
    ¬ (e.val.1 ∈ R ∧ e.val.2 ∈ R) ∧ ¬ (e.val.1 ∈ S ∧ e.val.2 ∈ S)

omit [Fintype V] [DecidableRel G.Adj] in
theorem outer_sides {e : Edge G} (he : IsRegionBoundaryEdge (R ∪ S) e) :
    IsRegionBoundaryEdge R e ∨ IsRegionBoundaryEdge S e := by
  simp only [IsRegionBoundaryEdge, Finset.mem_union] at *
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
theorem left_external {e : Edge G} (hd : Disjoint R S) (he : IsRegionBoundaryEdge R e)
    (hc : ¬ Cross R S e) : IsRegionBoundaryEdge (R ∪ S) e := by
  have h₁ := @Finset.disjoint_left.mp hd e.val.1
  have h₂ := @Finset.disjoint_left.mp hd e.val.2
  simp only [IsRegionBoundaryEdge, Cross, Finset.mem_union] at *
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
theorem right_external {e : Edge G} (hd : Disjoint R S) (he : IsRegionBoundaryEdge S e)
    (hc : ¬ Cross R S e) : IsRegionBoundaryEdge (R ∪ S) e := by
  have h₁ := @Finset.disjoint_left.mp hd e.val.1
  have h₂ := @Finset.disjoint_left.mp hd e.val.2
  simp only [IsRegionBoundaryEdge, Cross, Finset.mem_union] at *
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
theorem sides_unique {e : Edge G} (hd : Disjoint R S)
    (he : IsRegionBoundaryEdge (R ∪ S) e) (hs : IsRegionBoundaryEdge S e) :
    ¬ IsRegionBoundaryEdge R e := by
  have h₁ := @Finset.disjoint_left.mp hd e.val.1
  have h₂ := @Finset.disjoint_left.mp hd e.val.2
  simp only [IsRegionBoundaryEdge, Finset.mem_union] at *
  tauto

def combine (θ : Rim G R → Fin D) (η : Rim G S → Fin D)
    (e : Rim G (R ∪ S)) : Fin D :=
  if h : IsRegionBoundaryEdge R e.val then θ ⟨e.val,h⟩
  else η ⟨e.val,(outer_sides e.property).resolve_left h⟩

def plug (μ : SeamLabels G R S D) (θ : Rim G T → Fin D)
    (e : Rim G T) : Fin D :=
  if h : Cross R S e.val then μ ⟨e.val,h⟩ else θ e

omit [Fintype V] in
theorem plug_left [NeZero D] (hd : Disjoint R S)
    (μ : SeamLabels G R S D) (θ : Rim G R → Fin D) (η : Rim G S → Fin D) :
    finiteGluingBoundary R S R 0 μ (combine θ η) = plug μ θ := by
  funext e
  unfold finiteGluingBoundary plug
  split
  · rfl
  rename_i h
  have he := left_external hd e.property h
  rw [dite_eq_left he, combine]
  exact dite_eq_left e.property

omit [Fintype V] in
theorem plug_right [NeZero D] (hd : Disjoint R S)
    (μ : SeamLabels G R S D) (θ : Rim G R → Fin D) (η : Rim G S → Fin D) :
    finiteGluingBoundary R S S 0 μ (combine θ η) = plug μ η := by
  funext e
  unfold finiteGluingBoundary plug
  split
  · rfl
  rename_i h
  have he := right_external hd e.property h
  rw [dite_eq_left he, combine]
  exact dite_eq_right (sides_unique hd he e.property)

theorem field_union [NeZero D] (hd : Disjoint R S) (A : SiteRows G D 2) (U : Finset V)
    (θ : Rim G R → Fin D) (η : Rim G S → Fin D) (σ : Output G D (R ∪ S)) :
    graphOpenRegionNetwork (physicalField A U) (R ∪ S) (combine θ η) σ =
      ∑ μ : SeamLabels G R S D,
        graphOpenRegionNetwork (physicalField A U) R (plug μ θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
        graphOpenRegionNetwork (physicalField A U) S (plug μ η)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) := by
  rw [graphOpenRegionNetwork_union_fin _ R S hd]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [plug_left hd, plug_right hd]

end PEPSProofs.ReadoutBorn.SevenBoundary
