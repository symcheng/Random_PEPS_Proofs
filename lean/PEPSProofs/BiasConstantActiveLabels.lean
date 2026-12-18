import PEPSProofs.BiasConstantFullPorts

/-! Restrict the configuration sum to active labels in `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {A : Finset V} {a : DoubleConfig V}

structure Valid (G : SimpleGraph V) (A : Finset V) (a : DoubleConfig V) : Prop where
  site : ∀ u, u ∉ A → a.1.1 u = 0 ∧ a.2.1 u = 0
  edge : ∀ u w, s(u,w) ∈ doubleMarks a → G.Adj u w ∧ u ∈ A ∧ w ∈ A

def labels (G : SimpleGraph V) (A : Finset V) : Finset (DoubleConfig V) := by
  classical
  exact Finset.univ.filter (Valid G A)

theorem mem_labels : a ∈ labels G A ↔ Valid G A a := by
  classical
  simp [labels]

omit [DecidableEq V] in
theorem unmarked_iff {e : Sym2 V} :
    e ∉ doubleMarks a ↔ a.1.2 e = 0 ∧ a.2.2 e = 0 := by
  simp [doubleMarks]

def markGraph (a : DoubleConfig V) : SimpleGraph V :=
  fromEdgeSet (doubleMarks a : Set (Sym2 V))

def cluster (v : V) (a : DoubleConfig V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ (markGraph a).Reachable v u

variable {v u w : V}

omit [DecidableEq V] in
theorem mem_cluster : u ∈ cluster v a ↔ (markGraph a).Reachable v u := by
  classical
  simp [cluster]

omit [DecidableEq V] in
theorem cluster_closed (hu : u ∈ cluster v a) (he : s(u,w) ∈ doubleMarks a) :
    w ∈ cluster v a := by
  by_cases h : u = w
  · exact h ▸ hu
  exact mem_cluster.mpr ((mem_cluster.mp hu).trans
    (SimpleGraph.Adj.reachable (G := markGraph a) ⟨he, h⟩))

omit [DecidableEq V] in
theorem cluster_congr (v : V) {a b : DoubleConfig V} (h : doubleMarks a = doubleMarks b) :
    cluster v a = cluster v b := by
  ext u
  rw [mem_cluster, mem_cluster, markGraph, markGraph, h]

omit [DecidableEq V] in
theorem self_mem_cluster (v : V) (a : DoubleConfig V) : v ∈ cluster v a := by
  exact mem_cluster.mpr Reachable.rfl

omit [DecidableEq V] in
theorem cluster_subset (ha : Valid G A a) (hv : v ∈ A) : cluster v a ⊆ A := by
  intro u hu
  have h := mem_cluster.mp hu
  rw [reachable_iff_reflTransGen] at h
  cases h with
  | refl => exact hv
  | tail _ he => exact (ha.edge _ _ he.1).2.2

end PEPSProofs.BiasConstant
