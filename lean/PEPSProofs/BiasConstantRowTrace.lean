import PEPSProofs.BiasConstantRowKernel
import QICLean.Algebra.MatrixCyclicTracePower
import TNLean.PEPS.TorusLatticeGraph

/-! Cyclic row weights in the Markov count of `fd:sec:sevencount`. -/

open TNLean.PEPS (TorusVertex)

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L]

/-- Summing all spin assignments closes the row into a trace. -/
theorem cyclic_row_mass (P : Matrix Bool Bool ℝ) :
    (∑ x : ZMod L → Bool, ∏ i : ZMod L, P (x i) (x (i + 1))) = Matrix.trace (P ^ L) := by
  let e := (ZMod.finEquiv L).toEquiv
  rw [trace_pow_eq_sum_cyclic_product, ← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [e]

/-- The horizontal Markov weights on the torus have total mass at most two. -/
theorem row_mass :
    (∑ x : TorusVertex L L → Bool, ∏ v : TorusVertex L L,
      rowKernel (x v) (x (v.1 + 1, v.2))) ≤ 2 := by
  let rows : (ZMod L → ZMod L → Bool) ≃ (TorusVertex L L → Bool) :=
    ⟨fun f v ↦ f v.2 v.1, fun x j i ↦ x (i, j), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← rows.sum_comp]
  simp only [Fintype.prod_prod_type_right, rows, Equiv.coe_fn_mk]
  rw [← Fintype.prod_sum (fun _ : ZMod L ↦ fun x : ZMod L → Bool ↦
    ∏ i : ZMod L, rowKernel (x i) (x (i + 1)))]
  simp only [cyclic_row_mass, Finset.prod_const, Finset.card_univ, ZMod.card]
  exact rowKernel_trace_pow_le_two NeZero.one_le

/-- Swapping the two coordinates gives the same bound for vertical weights. -/
theorem column_mass :
    (∑ x : TorusVertex L L → Bool, ∏ v : TorusVertex L L,
      rowKernel (x v) (x (v.1, v.2 + 1))) ≤ 2 := by
  let swap := Equiv.prodComm (ZMod L) (ZMod L)
  rw [← (swap.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine le_trans (le_of_eq ?_) (row_mass (L := L))
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← swap.prod_comp]
  rfl

end PEPSProofs.BiasConstant
