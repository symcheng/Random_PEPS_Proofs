import TNLean.PEPS.TorusGraphSeamGauge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Opening a square-torus support at its least occupied seams. -/

open scoped BigOperators
open TNLean.PEPS (TorusVertex torusGraph torusEdgeEquiv torusGraphSeamCut torusRightEdge torusUpEdge
  torusGraph_adj_right torusGraph_adj_up)
open ManyBody (Edge)

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The seam edges with both endpoints in the support. -/
noncomputable def internalSeamEdges (S : Finset (TorusVertex L L)) (column row : ZMod L) :
    Finset (Edge (torusGraph L L)) :=
  (torusGraphSeamCut column row).filter fun e ↦ e.val.1 ∈ S ∧ e.val.2 ∈ S

private def eastOrigins (S : Finset (TorusVertex L L)) : Finset (TorusVertex L L) :=
  S.filter fun v ↦ (v.1 + 1, v.2) ∈ S

private def northOrigins (S : Finset (TorusVertex L L)) : Finset (TorusVertex L L) :=
  S.filter fun v ↦ (v.1, v.2 + 1) ∈ S

private def eastOnSeam (S : Finset (TorusVertex L L)) (c : ZMod L) : Finset (TorusVertex L L) :=
  (eastOrigins S).filter fun v ↦ v.1 + 1 = c

private def northOnSeam (S : Finset (TorusVertex L L)) (r : ZMod L) : Finset (TorusVertex L L) :=
  (northOrigins S).filter fun v ↦ v.2 + 1 = r

private theorem internalSeamEdges_eq_map (S : Finset (TorusVertex L L)) (c r : ZMod L) :
    internalSeamEdges S c r =
      ((eastOnSeam S c).disjSum (northOnSeam S r)).map torusEdgeEquiv.toEmbedding := by
  classical
  ext e
  obtain ⟨d, rfl⟩ := torusEdgeEquiv.surjective e
  rcases d with v | v
  · change torusRightEdge v ∈ _ ↔ torusEdgeEquiv (Sum.inl v) ∈ _
    have hEnds : ((torusRightEdge v).val.1 ∈ S ∧ (torusRightEdge v).val.2 ∈ S) ↔
        (v ∈ S ∧ (v.1 + 1, v.2) ∈ S) := by
      rcases Edge.ofAdj_endpoints (torusGraph_adj_right v.1 v.2) with ho | ho
      · simp [torusRightEdge, ho.1, ho.2]
      · simp [torusRightEdge, ho.1, ho.2, and_comm]
    simp only [internalSeamEdges, Finset.mem_filter, hEnds, eastOnSeam, eastOrigins,
      TNLean.PEPS.torusRightEdge_mem_graphSeamCut, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨he, h1, h2⟩
      exact ⟨Sum.inl v, Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, he⟩), rfl⟩
    · rintro ⟨d, hd, he⟩
      obtain rfl := torusEdgeEquiv.injective he
      simpa [and_comm] using hd
  · change torusUpEdge v ∈ _ ↔ torusEdgeEquiv (Sum.inr v) ∈ _
    have hEnds : ((torusUpEdge v).val.1 ∈ S ∧ (torusUpEdge v).val.2 ∈ S) ↔
        (v ∈ S ∧ (v.1, v.2 + 1) ∈ S) := by
      rcases Edge.ofAdj_endpoints (torusGraph_adj_up v.1 v.2) with ho | ho
      · simp [torusUpEdge, ho.1, ho.2]
      · simp [torusUpEdge, ho.1, ho.2, and_comm]
    simp only [internalSeamEdges, Finset.mem_filter, hEnds, northOnSeam, northOrigins,
      TNLean.PEPS.torusUpEdge_mem_graphSeamCut, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨he, h1, h2⟩
      exact ⟨Sum.inr v, Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, he⟩), rfl⟩
    · rintro ⟨d, hd, he⟩
      obtain rfl := torusEdgeEquiv.injective he
      simpa [and_comm] using hd

omit [Fact (1 < L)] [Fact (2 < L)] in
private theorem exists_seam_of_sum_le (f : ZMod L → ℕ) {n : ℕ} (h : ∑ r, f r ≤ n) :
    ∃ r, f r * L ≤ n := by
  obtain ⟨r, _, hmin⟩ := Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have hle : (∑ _r : ZMod L, f r) ≤ ∑ u, f u :=
    Finset.sum_le_sum fun u _ ↦ hmin u (Finset.mem_univ _)
  refine ⟨r, ?_⟩
  simpa [ZMod.card, mul_comm] using hle.trans h

/-- The manuscript's two seams delete together at most 2|S|/L
internal bonds of the native square torus, including for wrapped supports. -/
theorem exists_sparse_internalSeamEdges (S : Finset (TorusVertex L L)) :
    ∃ c r : ZMod L, (internalSeamEdges S c r).card * L ≤ 2 * S.card := by
  have hEast : ∑ c, (eastOnSeam S c).card ≤ S.card := by
    unfold eastOnSeam
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hNorth : ∑ r, (northOnSeam S r).card ≤ S.card := by
    unfold northOnSeam
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  obtain ⟨c, hc⟩ := exists_seam_of_sum_le (fun c ↦ (eastOnSeam S c).card) hEast
  obtain ⟨r, hr⟩ := exists_seam_of_sum_le (fun r ↦ (northOnSeam S r).card) hNorth
  refine ⟨c, r, ?_⟩
  rw [internalSeamEdges_eq_map, Finset.card_map, Finset.card_disjSum, Nat.add_mul]
  omega

end PEPSProofs.ReadoutBorn
