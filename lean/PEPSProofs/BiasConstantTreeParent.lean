import PEPSProofs.GraphPredecessor
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

/-! Root a connected graph at an arbitrary vertex and keep only the
parent bonds in the normalized partial Wick weight. -/

open SimpleGraph

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} {G : SimpleGraph V} {o : V}

structure WickParent (G : SimpleGraph V) (o : V) where
  p : V → V
  adj : ∀ v, v ≠ o → G.Adj (p v) v
  closer : ∀ v, v ≠ o → G.dist o (p v) < G.dist o v

theorem wickParent_exists (hG : G.Connected) (o : V) : Nonempty (WickParent G o) := by
  classical
  let h := PEPSProofs.ReadoutBorn.exists_adjacent_closer hG o
  refine ⟨⟨fun v ↦ if hv : v = o then o else (h v hv).choose, ?_, ?_⟩⟩
  · intro v hv
    rw [dite_eq_right hv]
    exact (h v hv).choose_spec.1
  · intro v hv
    rw [dite_eq_right hv]
    exact (h v hv).choose_spec.2

variable [Fintype V] [DecidableEq V] (T : WickParent G o)

def WickParent.children (v : V) : Finset V :=
  (Finset.univ.erase o).filter fun u ↦ T.p u = v

variable [DecidableRel G.Adj]

theorem WickParent.children_subset (v : V) :
    T.children v ⊆ G.neighborFinset v := by
  intro u hu
  obtain ⟨hu', hp⟩ := Finset.mem_filter.mp hu
  rw [← hp]
  exact (G.mem_neighborFinset _ _).mpr (T.adj u (Finset.mem_erase.mp hu').1)

theorem WickParent.children_lt {v : V} (hv : v ≠ o) :
    (T.children v).card < G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_lt_card ⟨T.children_subset v, fun h ↦ ?_⟩
  have hp := h ((G.mem_neighborFinset v (T.p v)).mpr (T.adj v hv).symm)
  obtain ⟨hu, he⟩ := Finset.mem_filter.mp hp
  have hc := T.closer (T.p v) (Finset.mem_erase.mp hu).1
  rw [he] at hc
  exact (T.closer v hv).asymm hc

include T in
theorem WickParent.prune (f : Sym2 V → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hf' : ∀ e, f e ≤ 1) :
    (∏ e ∈ G.edgeFinset, f e) ≤ ∏ v ∈ Finset.univ.erase o, f s(T.p v, v) := by
  let edge := fun v ↦ s(T.p v, v)
  have sub : (Finset.univ.erase o).image edge ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (T.adj v (Finset.mem_erase.mp hv).1)
  have hinj : Set.InjOn edge (Finset.univ.erase o : Finset V) := by
    intro u hu v hv he
    rcases Sym2.eq_iff.mp he with h | ⟨h₁, h₂⟩
    · exact h.2
    have a := T.closer u (Finset.mem_erase.mp hu).1
    have b := T.closer v (Finset.mem_erase.mp hv).1
    rw [h₁] at a
    rw [← h₂] at b
    exact (a.asymm b).elim
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun e _ ↦ hf e)
    (fun e _ _ ↦ hf' e)).trans_eq ?_
  exact Finset.prod_image hinj

omit [DecidableRel G.Adj] in
theorem WickParent.prod_children (g : V → ℝ) :
    (∏ v, g v ^ (T.children v).card) =
      ∏ u ∈ Finset.univ.erase o, g (T.p u) := by
  simpa only [WickParent.children, Finset.prod_const] using
    Finset.prod_fiberwise' (Finset.univ.erase o) T.p g

end PEPSProofs.BiasConstant
