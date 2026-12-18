import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A common predecessor for the Born deletion order and Wick spin tree. -/

namespace PEPSProofs.ReadoutBorn

variable {V : Type*}

theorem exists_adjacent_closer {J : SimpleGraph V} (hJ : J.Connected) (root x : V) (hx : x ≠ root) :
    ∃ y : V, J.Adj y x ∧ J.dist root y < J.dist root x := by
  obtain ⟨walk, hWalk⟩ := (hJ root x).exists_walk_length_eq_dist
  have hNN : ¬ walk.Nil := fun h ↦ hx h.eq.symm
  refine ⟨walk.penultimate, walk.adj_penultimate hNN, ?_⟩
  calc
    J.dist root walk.penultimate ≤ walk.dropLast.length := J.dist_le _
    _ < walk.length := Nat.lt_of_succ_le (walk.length_dropLast_add_one hNN).le
    _ = J.dist root x := hWalk

end PEPSProofs.ReadoutBorn
