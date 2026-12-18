import PEPSProofs.GaugeGroupingColumnFactorization

/-! An unrecorded vertical bond uses the same virtual label in both incident rows. -/

open Matrix
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

/-- Ordinary vertical labels suffice when all recorded insertions are horizontal. -/
theorem gaugeColumnMatrix_verticalIdentity {p d k : ℕ}
    (A : Fin (k+1) → (Fin 4 → Fin d) → Fin p → ℂ)
    (output : (Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
    (input : (Fin (k+1) → Fin d) × Fin d × Fin d) :
    gaugeColumnMatrix A (fun _ ↦ 1) output input =
      ∑ V : Fin k → Fin d,
        ∏ y : Fin (k+1),
          A y ![Fin.lastCases input.2.2 V y, output.1 y,
            Fin.cases input.2.1 V y, input.1 y] (output.2 y) := by
  classical
  let E : (Fin k → Fin d) ↪ (Fin k → Fin d × Fin d) :=
    ⟨fun V j ↦ (V j,V j), fun _ _ h ↦ funext fun j ↦ congrArg Prod.fst (congrFun h j)⟩
  let f (V : Fin k → Fin d × Fin d) :=
    (∏ j, (1 : Matrix (Fin d) (Fin d) ℂ) (V j).1 (V j).2) *
      ∏ y : Fin (k+1), A y
        ![Fin.lastCases input.2.2 (fun j ↦ (V j).2) y, output.1 y,
          Fin.cases input.2.1 (fun j ↦ (V j).1) y, input.1 y] (output.2 y)
  change (∑ V, f V) = _
  calc
    _ = ∑ q : Fin k → Fin d, f (E q) := by
      rw [← Finset.sum_map]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro V _ hV
      have he : ∃ j, (V j).1 ≠ (V j).2 := by
        by_contra hh
        push Not at hh
        apply hV
        refine Finset.mem_map.mpr ⟨fun j ↦ (V j).1, Finset.mem_univ _, ?_⟩
        funext j
        exact Prod.ext rfl (hh j)
      obtain ⟨j,hj⟩ := he
      unfold f
      have hz : (∏ i : Fin k, (1 : Matrix (Fin d) (Fin d) ℂ) (V i).1 (V i).2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (show (1 : Matrix (Fin d) (Fin d) ℂ) (V j).1 (V j).2 = 0 from Matrix.one_apply_ne hj)
      rw [hz, zero_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h (j : Fin k) : E q j = (q j,q j) := rfl
      simp only [f, h, Matrix.one_apply, ite_true, Finset.prod_const_one, one_mul]

end PEPSProofs.GaugeGrouping
