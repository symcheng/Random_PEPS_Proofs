import PEPSProofs.CheckerboardSevenSpliceJoin

/-! Count each internal bond and each bond to the earlier region exactly once. -/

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

def bonds (G : SimpleGraph V) [DecidableRel G.Adj] (R T : Finset V) : Finset (Edge G) :=
  Finset.univ.filter fun e ↦ (e.val.1 ∈ R ∧ e.val.2 ∈ T) ∨ (e.val.1 ∈ T ∧ e.val.2 ∈ R)

def middle (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) : Finset (Edge G) :=
  Finset.univ.filter fun e ↦ e.val.1 ∈ R ∧ e.val.2 ∈ R

theorem mem_bonds {e : Edge G} :
    e ∈ bonds G R T ↔ (e.val.1 ∈ R ∧ e.val.2 ∈ T) ∨ (e.val.1 ∈ T ∧ e.val.2 ∈ R) := by
  simp only [bonds, Finset.mem_filter, Finset.mem_univ, true_and]

theorem bonds_union (G : SimpleGraph V) [DecidableRel G.Adj] (R S T : Finset V) :
    bonds G (R ∪ S) T = bonds G R T ∪ bonds G S T := by
  ext e
  rw [Finset.mem_union, mem_bonds, mem_bonds, mem_bonds, Finset.mem_union, Finset.mem_union]
  tauto

theorem bonds_disjoint (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    Disjoint (bonds G R T) (bonds G S T) := by
  rw [Finset.disjoint_left]
  intro e he hf
  rw [mem_bonds] at he hf
  rcases he with h | h <;> rcases hf with g | g
  · exact Finset.disjoint_left.mp hd h.1 g.1
  · exact Finset.disjoint_left.mp hr h.1 g.1
  · exact Finset.disjoint_left.mp hs g.1 h.1
  · exact Finset.disjoint_left.mp hd h.2 g.2

theorem bonds_rim (hr : Disjoint R T) {e : Edge G} (he : e ∈ bonds G R T) :
    IsRegionBoundaryEdge R e := by
  rcases mem_bonds.mp he with h | h
  · exact Or.inl ⟨h.1, fun hv ↦ Finset.disjoint_left.mp hr hv h.2⟩
  · exact Or.inr ⟨fun hv ↦ Finset.disjoint_left.mp hr hv h.1,h.2⟩

theorem bonds_seam (hd : Disjoint R S) {e : Edge G} :
    e ∈ bonds G R S ↔ Cross R S e := by
  have h₁ := @Finset.disjoint_left.mp hd e.val.1
  have h₂ := @Finset.disjoint_left.mp hd e.val.2
  rw [mem_bonds]
  simp only [Cross, Finset.mem_union]
  tauto

theorem middle_union (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) :
    middle G (R ∪ S) = middle G R ∪ middle G S ∪ bonds G R S := by
  ext e
  rw [Finset.mem_union, mem_bonds]
  simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  tauto

theorem middle_card (hd : Disjoint R S) :
    (middle G (R ∪ S)).card =
      (middle G R).card + (middle G S).card + (bonds G R S).card := by
  have h₁ : Disjoint (middle G R) (middle G S) := by
    rw [Finset.disjoint_left]
    intro e he hf
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp hf).2.1
  have h₂ : Disjoint (middle G R ∪ middle G S) (bonds G R S) := by
    rw [Finset.disjoint_left]
    intro e he hf
    have hx := (bonds_seam hd).mp hf
    rcases Finset.mem_union.mp he with h | h
    · exact hx.2.1 (Finset.mem_filter.mp h).2
    · exact hx.2.2 (Finset.mem_filter.mp h).2
  rw [middle_union, Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁]

theorem internal_count (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    Fintype.card (RegionCut G R).InternalEdge = (middle G R).card := by
  let e : Core G R ≃ ↥(middle G R) :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [middle]
  rw [← Fintype.card_congr (edgesIn G R), Fintype.card_congr e, Fintype.card_coe]

end PEPSProofs.ReadoutBorn.SevenBoundary
