import PEPSProofs.CheckerboardSevenBondContact

/-! Attach a fresh block to both ratios after the seed, keeping the same measured history. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

theorem attach_block {H B C T U : Finset V} {y : H → Fin 2} {A Z a z : ℝ≥0∞}
    (hc : C ⊆ T) (ht : T ⊆ U)
    (h : afterSeed G H y B C T A Z) (hp : afterSeed G H y B T U a z) :
    afterSeed G H y B C U (a * A) (z * Z) := by
  have hs : T \ C ⊆ U \ C := Finset.sdiff_subset_sdiff ht le_rfl
  have he : (U \ C) \ (T \ C) = U \ T := by
    ext x
    simp only [Finset.mem_sdiff]
    have : x ∈ C → x ∈ T := fun h ↦ hc h
    tauto
  have hd : Disjoint (Finset.univ \ T) (T \ C) :=
    Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  have hu : Disjoint (Finset.univ \ U) (T \ C) :=
    Finset.sdiff_disjoint.mono_right (Finset.sdiff_subset.trans ht)
  rw [mul_comm a, mul_comm z]
  exact ⟨sharp_cut_append hs (hd.mono_left Finset.inter_subset_right)
    (hu.mono_left Finset.inter_subset_right) h.1 (by rw [he]; exact hp.1),
    sharp_cut_append hs hd hu h.2 (by rw [he]; exact hp.2)⟩

theorem single_block (H : Finset V) (y : H → Fin 2) (B T : Finset V) {v : V}
    (hv : v ∉ T) {i : Fin 3} (hi : supportDegree G T v = i.val + 2)
    {dark : Bool} (hc : v ∈ H → dark = true) :
    afterSeed G H y B T (insert v T) (singleCost dark i) (singleCost false i) := by
  have he : insert v T \ T = {v} := by rw [Finset.insert_sdiff_of_notMem _ hv]; simp
  unfold afterSeed
  rw [he]
  refine ⟨(single_cut H y B T hv hi).mono_cost ?_, single_trace T hv hi⟩
  by_cases h : v ∈ H
  · simp [h, hc h]
  cases dark <;> simp [h, (singleCost_order i).2]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
