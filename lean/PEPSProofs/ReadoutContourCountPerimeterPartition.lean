import PEPSProofs.ReadoutContourCountFilled
import PEPSProofs.ReadoutContourCountWideDilation

/-! The exterior perimeter and the perimeters of individual holes
partition the outward edges of the actual occupied support. -/

open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Finite support of a connected component of the empty sites. -/
noncomputable def complementaryRegionFinset {S : Finset V}
    (C : (G.induce (S : Set V)ᶜ).ConnectedComponent) : Finset V := by
  classical
  letI : Fintype ↥(complementaryRegion C) := Fintype.ofFinite _
  exact (complementaryRegion C).toFinset

private theorem mem_region_iff {S : Finset V} (C : (G.induce (S : Set V)ᶜ).ConnectedComponent) {y : V} :
    y ∈ complementaryRegionFinset G C ↔ y ∈ complementaryRegion C := by
  let : Fintype ↥(complementaryRegion C) := Fintype.ofFinite _
  exact Set.mem_toFinset

private theorem component_eq_iff {S : Finset V} (C : (G.induce (S : Set V)ᶜ).ConnectedComponent)
    {y : V} (hy : y ∉ S) :
    y ∈ complementaryRegionFinset G C ↔ (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨y, hy⟩ = C := by
  rw [mem_region_iff, complementaryRegion]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro he
    exact ⟨⟨y, hy⟩, he, rfl⟩

private theorem region_disjoint {S : Finset V} (C : (G.induce (S : Set V)ᶜ).ConnectedComponent)
    {y : V} (hy : y ∈ complementaryRegionFinset G C) : y ∉ S := by
  obtain ⟨u, _, rfl⟩ := (mem_region_iff G C).mp hy
  exact u.property

private theorem no_other_component_edge {S : Finset V} (C : (G.induce (S : Set V)ᶜ).ConnectedComponent)
    {a b : V} (ha : a ∈ complementaryRegionFinset G C) (hb : b ∉ S) (e : G.Adj a b) :
    b ∈ complementaryRegionFinset G C := by
  obtain ⟨u, hu, rfl⟩ := (mem_region_iff G C).mp ha
  exact (mem_region_iff G C).mpr
    ⟨⟨b, hb⟩, C.mem_supp_of_adj_mem_supp hu (show (G.induce (S : Set V)ᶜ).Adj u ⟨b, hb⟩ from e), rfl⟩

variable [DecidableEq V] [DecidableRel G.Adj]

private theorem boundaryCount_double_sum (S : Finset V) :
    supportBoundaryCount G S =
      ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, if G.Adj a b then 1 else 0 := by
  unfold supportBoundaryCount
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_boole]
  congr 1
  ext b
  simp [and_comm]

/-- Reversing the oriented edges identifies the two boundary counts. -/
theorem supportBoundaryCount_complement (S : Finset V) :
    supportBoundaryCount G (Finset.univ \ S) = supportBoundaryCount G S := by
  have hComp : (Finset.univ : Finset V) \ (Finset.univ \ S) = S := by
    ext v
    simp
  rw [boundaryCount_double_sum G, boundaryCount_double_sum G, hComp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact if_congr (G.adj_comm _ _) rfl rfl

private theorem complementaryRegion_boundaryCount {S : Finset V}
    (C : (G.induce (S : Set V)ᶜ).ConnectedComponent) :
    supportBoundaryCount G (complementaryRegionFinset G C) =
      ∑ b ∈ complementaryRegionFinset G C, ∑ a ∈ S, if G.Adj a b then 1 else 0 := by
  unfold supportBoundaryCount
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_boole]
  congr 1
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨he, hnot⟩
    exact ⟨by_contra fun hn ↦ hnot (no_other_component_edge G C hb hn he), he.symm⟩
  · rintro ⟨ha, he⟩
    exact ⟨he.symm, fun h ↦ region_disjoint G C h ha⟩

/-- Every original outward edge belongs to exactly one empty component. -/
theorem supportBoundaryCount_eq_sum_components (S : Finset V) :
    letI : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
    supportBoundaryCount G S = ∑ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
      supportBoundaryCount G (complementaryRegionFinset G C) := by
  classical
  let : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  let I := (G.induce (S : Set V)ᶜ).ConnectedComponent
  let R (C : I) := complementaryRegionFinset G C
  have hCol (a b : V) (hb : b ∈ Finset.univ \ S) :
      (∑ C : I, if b ∈ R C ∧ G.Adj a b then (1 : ℕ) else 0) = if G.Adj a b then 1 else 0 := by
    by_cases he : G.Adj a b
    · simp only [he, and_true, ite_true, R, component_eq_iff G _ (Finset.mem_sdiff.mp hb).2]
      simp
    · simp [he]
  have hFilter (C : I) : (Finset.univ \ S).filter (fun b ↦ b ∈ R C) = R C := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact region_disjoint G C
  calc
    supportBoundaryCount G S =
        ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, ∑ C : I, if b ∈ R C ∧ G.Adj a b then (1 : ℕ) else 0 := by
      rw [boundaryCount_double_sum G]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ (hCol a b hb).symm
    _ = ∑ a ∈ S, ∑ C : I, ∑ b ∈ Finset.univ \ S, if b ∈ R C ∧ G.Adj a b then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ C : I, ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, if b ∈ R C ∧ G.Adj a b then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ C : I, ∑ a ∈ S, ∑ b ∈ R C, if G.Adj a b then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      calc
        _ = ∑ b ∈ Finset.univ \ S, if b ∈ R C then if G.Adj a b then 1 else 0 else 0 := by
          exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ R C <;> simp [hb]
        _ = _ := by rw [← Finset.sum_filter, hFilter C]
    _ = _ := Finset.sum_congr rfl fun C _ ↦
      Finset.sum_comm.trans (complementaryRegion_boundaryCount G C).symm

/-- The perimeter decomposes into the filled outer perimeter and the
perimeters of the holes. The chosen component is the exterior. -/
theorem supportBoundaryCount_eq_filled_add_holes (S : Finset V)
    (E : (G.induce (S : Set V)ᶜ).ConnectedComponent) :
    letI : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
    letI : DecidableEq (G.induce (S : Set V)ᶜ).ConnectedComponent := Classical.decEq _
    supportBoundaryCount G S = supportBoundaryCount G (Finset.univ \ complementaryRegionFinset G E) +
      ∑ C ∈ Finset.univ.erase E, supportBoundaryCount G (complementaryRegionFinset G C) := by
  classical
  let : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  rw [supportBoundaryCount_complement G, supportBoundaryCount_eq_sum_components G]
  rw [add_comm]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ E)).symm

end PEPSProofs.ReadoutBorn
