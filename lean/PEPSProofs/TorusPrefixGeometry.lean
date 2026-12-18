import TNLean.PEPS.TorusLatticeGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Logic.Equiv.Fin.Basic

/-! The deterministic row-major prefix and torus ball of `def:apl`. -/

namespace PEPSProofs

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj)

variable (L : ℕ) [NeZero L]

/-- TNLean's torus coordinates ordered by row, then by column. -/
def rowMajorIndex : TorusVertex L L ≃ Fin (L * L) :=
  ((Equiv.prodComm _ _).trans
    ((ZMod.finEquiv L).symm.toEquiv.prodCongr (ZMod.finEquiv L).symm.toEquiv)).trans finProdFinEquiv

/-- The sites already inserted before index `i` (zero-based). -/
def rowMajorPrefix (i : ℕ) : Finset (TorusVertex L L) :=
  Finset.univ.filter fun v ↦ (rowMajorIndex L v).val < i

theorem rowMajorPrefix_zero : rowMajorPrefix L 0 = ∅ := by
  simp [rowMajorPrefix]

theorem rowMajorPrefix_full : rowMajorPrefix L (L * L) = Finset.univ := by
  simp [rowMajorPrefix]

theorem root_not_mem_rowMajorPrefix (i : Fin (L * L)) :
    (rowMajorIndex L).symm i ∉ rowMajorPrefix L i := by
  simp [rowMajorPrefix]

theorem rowMajorPrefix_succ (i : Fin (L * L)) :
    rowMajorPrefix L (i + 1 : ℕ) = insert ((rowMajorIndex L).symm i) (rowMajorPrefix L i) := by
  ext v
  simp only [rowMajorPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [Equiv.eq_symm_apply]
  constructor
  · intro hv
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (h | h)
    · simp [h]
    · exact h.trans (Nat.lt_succ_self _)

variable {L} [Fact (1 < L)]

/-- The closed graph-distance ball appearing in the truncation. -/
noncomputable def torusPrefixBall (root : TorusVertex L L) (r : ℕ) : Finset (TorusVertex L L) :=
  open scoped Classical in
  Finset.univ.filter fun v ↦ (torusGraph L L).edist root v ≤ r

/-- The locally retained subset used at the insertion of site `i`. -/
noncomputable def localRowMajorPrefix (i : Fin (L * L)) (r : ℕ) : Finset (TorusVertex L L) :=
  rowMajorPrefix L i ∩ torusPrefixBall ((rowMajorIndex L).symm i) r

theorem root_not_mem_localRowMajorPrefix (i : Fin (L * L)) (r : ℕ) :
    (rowMajorIndex L).symm i ∉ localRowMajorPrefix i r := by
  intro h
  exact root_not_mem_rowMajorPrefix L i (Finset.mem_inter.mp h).1

private theorem torus_adj_int_step {v w : TorusVertex L L} (h : (torusGraph L L).Adj v w) :
    ∃ a b : ℤ, a.natAbs + b.natAbs = 1 ∧ w = (v.1 + a, v.2 + b) := by
  rcases (torusGraph_adj v w).mp h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact ⟨1, 0, by decide, Prod.ext (by simpa using hx.symm) (by simpa using hy.symm)⟩
  · exact ⟨-1, 0, by decide, Prod.ext (by simpa [sub_eq_add_neg] using (eq_sub_of_add_eq hx)) (by simpa using hy.symm)⟩
  · exact ⟨0, 1, by decide, Prod.ext (by simpa using hx.symm) (by simpa using hy.symm)⟩
  · exact ⟨0, -1, by decide, Prod.ext (by simpa using hx.symm) (by simpa [sub_eq_add_neg] using (eq_sub_of_add_eq hy))⟩

theorem torus_walk_integer_displacement {v w : TorusVertex L L} (path : (torusGraph L L).Walk v w) :
    ∃ a b : ℤ, a.natAbs + b.natAbs ≤ path.length ∧ w = (v.1 + a, v.2 + b) := by
  induction path with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | @cons x y z h p ih =>
    obtain ⟨a, b, hab, hy⟩ := torus_adj_int_step h
    obtain ⟨c, d, hcd, hz⟩ := ih
    refine ⟨a + c, b + d, ?_, ?_⟩
    · have h₁ := Int.natAbs_add_le a c
      have h₂ := Int.natAbs_add_le b d
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · rw [hz, hy]
      simp [Int.cast_add, add_assoc]

/-- An actual graph ball fits in the cyclic image of its coordinate box,
with lifts obeying the Manhattan radius bound. -/
theorem mem_torusPrefixBall_integer_displacement {root v : TorusVertex L L} {r : ℕ}
    (hv : v ∈ torusPrefixBall root r) :
    ∃ a b : ℤ, a.natAbs + b.natAbs ≤ r ∧ v = (root.1 + a, root.2 + b) := by
  have hd : (torusGraph L L).edist root v ≤ r := by
    simpa [torusPrefixBall] using hv
  have hfinite : (torusGraph L L).edist root v ≠ ⊤ := by
    exact ne_of_lt (hd.trans_lt (by simp))
  obtain ⟨walk, hlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfinite
  obtain ⟨a, b, hbound, hcoord⟩ := torus_walk_integer_displacement walk
  have hlen' : walk.length ≤ r := by exact_mod_cast hlen.symm ▸ hd
  exact ⟨a, b, hbound.trans hlen', hcoord⟩

end PEPSProofs
