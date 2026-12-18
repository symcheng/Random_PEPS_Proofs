import PEPSProofs.ReadoutContourCountCycle
import Mathlib.Data.ZMod.Basic

/-! The edge set of a closed trail is even. The parity calculation follows
the walk, so it applies to the cycle extracted from the dual boundary. -/

open scoped BigOperators
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def vertexBit (v u : V) : ZMod 2 := if v = u then 1 else 0

private def incidenceBit (v : V) (e : Sym2 V) : ZMod 2 := if v ∈ e then 1 else 0

private theorem incidenceBit_pair (v a b : V) (hab : a ≠ b) :
    incidenceBit v s(a, b) = vertexBit v a + vertexBit v b := by
  by_cases ha : v = a
  · simp [incidenceBit, vertexBit, Sym2.mem_iff, ha, hab]
  · simp [incidenceBit, vertexBit, Sym2.mem_iff, ha]

private theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
  exact h a

private theorem trail_incidence_eq_endpoints {a b : V} (p : G.Walk a b) (hp : p.IsTrail) (v : V) :
    (∑ e ∈ p.edges.toFinset, incidenceBit v e) = vertexBit v a + vertexBit v b := by
  induction p with
  | nil => simp [bit_add_self]
  | @cons a c b e p ih =>
    rw [Walk.isTrail_cons] at hp
    have hn : s(a, c) ∉ p.edges.toFinset := by simpa using hp.2
    rw [Walk.edges_cons, List.toFinset_cons, Finset.sum_insert hn, incidenceBit_pair _ _ _ e.ne, ih hp.1]
    rw [add_assoc, ← add_assoc (vertexBit v c), bit_add_self, zero_add]

/-- The spanning subgraph given by the edges traversed by a designated walk. -/
def trailEdgeGraph {a b : V} (p : G.Walk a b) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ p.edges}

omit [DecidableEq V] in
theorem trailEdgeGraph_le {a b : V} (p : G.Walk a b) : trailEdgeGraph p ≤ G := by
  rw [trailEdgeGraph, SimpleGraph.fromEdgeSet_le]
  intro e he
  exact p.edges_subset_edgeSet he.1

omit [DecidableEq V] in
theorem trailEdgeGraph_adj_iff {a b x y : V} (p : G.Walk a b) :
    (trailEdgeGraph p).Adj x y ↔ s(x, y) ∈ p.edges := by
  rw [trailEdgeGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · exact fun h ↦ h.1
  · intro h
    have hadj : G.Adj x y := p.edges_subset_edgeSet h
    exact ⟨h, hadj.ne⟩

instance trailEdgeGraph_decidableAdj {a b : V} (p : G.Walk a b) : DecidableRel (trailEdgeGraph p).Adj :=
  fun _ _ ↦ decidable_of_iff _ (trailEdgeGraph_adj_iff p).symm

private theorem trailEdgeGraph_edgeFinset [Fintype V] {a b : V} (p : G.Walk a b) :
    (trailEdgeGraph p).edgeFinset = p.edges.toFinset := by
  ext e
  obtain ⟨a, b⟩ := e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, trailEdgeGraph_adj_iff, List.mem_toFinset]

/-- Every vertex of the edge graph of a simple cycle has even degree. -/
theorem trailEdgeGraph_even_degree [Fintype V] {root : V}
    (p : G.Walk root root) (hp : p.IsTrail) (v : V) : Even ((trailEdgeGraph p).degree v) := by
  classical
  let T := trailEdgeGraph p
  change Even (T.degree v)
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter,
    trailEdgeGraph_edgeFinset]
  rw [Finset.natCast_card_filter]
  change (∑ e ∈ p.edges.toFinset, incidenceBit v e) = 0
  rw [trail_incidence_eq_endpoints p hp v, bit_add_self]

end PEPSProofs.ReadoutBorn
