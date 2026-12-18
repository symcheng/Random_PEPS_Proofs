import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! A finite nonempty even graph contains a simple cycle. This extracts a
candidate boundary contour before applying the planar separation argument. -/

open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem component_degree_eq (C : G.ConnectedComponent) (v : C)
    [Fintype ↑(C.toSimpleGraph.neighborSet v)] :
    C.toSimpleGraph.degree v = G.degree v.val := by
  classical
  let e : ↥(C.toSimpleGraph.neighborSet v) ≃ ↥(G.neighborSet v.val) :=
    { toFun := fun w ↦ ⟨w.val.val, w.property⟩
      invFun := fun w ↦ ⟨⟨w.val, C.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

theorem exists_cycle_of_even_degrees (hSome : ∃ a b, G.Adj a b)
    (hEven : ∀ v, Even (G.degree v)) : ∃ v, ∃ p : G.Walk v v, p.IsCycle := by
  classical
  by_contra! hNo
  have hAcyclic : G.IsAcyclic := hNo
  obtain ⟨a, b, hab⟩ := hSome
  let C := G.connectedComponentMk a
  have ha : a ∈ C := ConnectedComponent.connectedComponentMk_mem
  have hb : b ∈ C := C.mem_supp_of_adj_mem_supp ha hab
  let a' : C := ⟨a, ha⟩
  let b' : C := ⟨b, hb⟩
  have : Nontrivial C := ⟨⟨a', b', fun h ↦ hab.ne (congrArg Subtype.val h)⟩⟩
  let : Fintype C := Fintype.ofFinite C
  let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  have hT : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hAcyclic.induce C.supp⟩
  obtain ⟨v, hOne⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hv : G.degree v.val = 1 := (component_degree_eq G C v).symm.trans hOne
  exact (by decide : ¬Even (1 : ℕ)) (hv ▸ hEven v.val)

end PEPSProofs.ReadoutBorn
