import PEPSProofs.CheckerboardSevenSpliceClosed
import PEPSProofs.CheckerboardSevenSpliceProduct

/-! Distribute the earlier closed labels among the two outputs without duplication. -/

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

def recordSites (G : SimpleGraph V) [DecidableRel G.Adj] (R S T : Finset V) :
    ↥(bonds G R T ∪ bonds G S T) ≃ ↥(bonds G (R ∪ S) T) :=
  Equiv.subtypeEquivRight fun e ↦ by rw [bonds_union]

def packRecords (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    Records G D R T × Records G D S T ≃ Records G D (R ∪ S) T :=
  (Equiv.piFinsetUnion (fun _ : Edge G ↦ Fin D) (bonds_disjoint hr hs hd)).trans
    ((recordSites G R S T).arrowCongr (Equiv.refl _))

theorem pack_left (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (k : Records G D R T) (l : Records G D S T) {e : Edge G}
    (h : e ∈ bonds G R T) (hu : e ∈ bonds G (R ∪ S) T) :
    packRecords hr hs hd (k,l) ⟨e,hu⟩ = k ⟨e,h⟩ := by
  exact Equiv.piFinsetUnion_left (fun _ : Edge G ↦ Fin D) (bonds_disjoint hr hs hd)
    h (Finset.mem_union_left _ h)

theorem pack_right (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (k : Records G D R T) (l : Records G D S T) {e : Edge G}
    (h : e ∈ bonds G S T) (hu : e ∈ bonds G (R ∪ S) T) :
    packRecords hr hs hd (k,l) ⟨e,hu⟩ = l ⟨e,h⟩ := by
  exact Equiv.piFinsetUnion_right (fun _ : Edge G ↦ Fin D) (bonds_disjoint hr hs hd)
    h (Finset.mem_union_right _ h)

theorem start_union [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (k : Records G D R T) (l : Records G D S T) :
    start (R ∪ S) T (packRecords hr hs hd (k,l)) () =
      combine (start R T k ()) (start S T l ()) := by
  funext e
  have he : e.val ∈ bonds G (R ∪ S) T ↔ e.val ∈ bonds G R T ∨ e.val ∈ bonds G S T := by
    rw [bonds_union, Finset.mem_union]
  by_cases hu : e.val ∈ bonds G (R ∪ S) T
  · rw [start, dite_eq_left hu]
    rcases he.mp hu with h | h
    · rw [pack_left hr hs hd _ _ h, combine, dite_eq_left (bonds_rim hr h), start]
      symm
      exact dite_eq_left h
    · rw [pack_right hr hs hd _ _ h, combine, dite_eq_right (sides_unique hd e.property
        (bonds_rim hs h)), start]
      symm
      exact dite_eq_left h
  · rw [start, dite_eq_right hu, combine]
    split
    · symm
      exact dite_eq_right (fun h ↦ hu (he.mpr (Or.inl h)))
    · symm
      exact dite_eq_right (fun h ↦ hu (he.mpr (Or.inr h)))

theorem vacuum_pair {O : Type*} [Fintype O] (A : O → Unit × Unit → ℂ) :
    energy A (attach vacuum vacuum) = ∑ o, ‖A o ((),())‖ ^ 2 := by
  rw [energy_eq]
  simp [Fintype.sum_prod_type, attach, vacuum]

theorem initial_energy [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2) :
    energy (net (R ∪ S) (start (R ∪ S) T) (scaleAt D (powers G (R ∪ S) T)) w U z) vacuum =
      energy (net (R ∪ S) (merge (start R T) (start S T))
        (scaleAt D (powers G (R ∪ S) T)) w U z) (attach vacuum vacuum) := by
  rw [column_energy _ vacuum_norm () (fun _ _ ↦ Subsingleton.elim _ _), vacuum_pair,
    ← ((packRecords hr hs hd).prodCongr (Equiv.refl (Output G D (R ∪ S)))).sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rcases o with ⟨⟨k,l⟩,σ⟩
  simp only [net, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, start_union, merge]

end PEPSProofs.ReadoutBorn.SevenBoundary
