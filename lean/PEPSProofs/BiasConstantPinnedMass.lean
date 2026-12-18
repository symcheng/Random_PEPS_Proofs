import PEPSProofs.BiasConstantFreeEdges
import PEPSProofs.BiasConstantClusterEvent
import PEPSProofs.BiasConstantRowKernel

/-! Prescribed cluster weights for the cyclic Markov measure of
`fd:sec:sevencount` at the parameters of `bias:eq:contourcriterion`. -/

noncomputable section

namespace PEPSProofs.BiasConstant

open PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V)

/-- Ratio to the target marginal on a prescribed edge, and one on a free edge. -/
def fixedRatio (v u : V) : ℝ :=
  if v ∈ S then (if u ∈ S then 21 / 16 else 19 / 24)
  else if u ∈ S then 19 / 24
  else if v ∈ neighborhoodRing G S ∧ u ∈ neighborhoodRing G S then 41 / 36 else 1

private def marginal (s : Bool) : ℝ := if s then 2 / 5 else 3 / 5

private def centeredSpin (s : Bool) : ℝ := if s then -3 / 2 else 1

private def pinnedSite (v : V) (s : Bool) : ℝ :=
  if (v ∈ S → s = true) ∧ (v ∈ neighborhoodRing G S → s = false) then marginal s else 0

private theorem pinned_marginals :
    (∏ v, ∑ s, pinnedSite G S v s) =
      (2 / 5 : ℝ) ^ S.card * (3 / 5 : ℝ) ^ (neighborhoodRing G S).card := by
  have site (v : V) : (∑ s, pinnedSite G S v s) =
      (if v ∈ S then (2 / 5 : ℝ) else 1) *
      (if v ∈ neighborhoodRing G S then (3 / 5 : ℝ) else 1) := by
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ S
    · have hr : v ∉ neighborhoodRing G S := by
        intro h
        obtain ⟨_, _, hw⟩ := Finset.mem_biUnion.mp h
        exact (Finset.mem_sdiff.mp hw).2 hv
      norm_num [pinnedSite, marginal, hv, hr]
    · by_cases hr : v ∈ neighborhoodRing G S <;> norm_num [pinnedSite, marginal, hv, hr]
  simp_rw [site, Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const]

/-- A neighbor of a site in the support must be prescribed. Thus a free edge
has neither endpoint in the support, and at most one on the ring. -/
private theorem pinned_transition {x : V → Bool} (hx : Prescribed G S x)
    {v u : V} (hvu : G.Adj v u) :
    marginal (x u) * (if v ∉ S ∧ u ∉ S ∧ ¬(v ∈ neighborhoodRing G S ∧ u ∈ neighborhoodRing G S)
      then 1 + (5 / 36 : ℝ) * centeredSpin (x v) * centeredSpin (x u) else 1) *
      fixedRatio G S v u = rowKernel (x v) (x u) := by
  have ring_of_adj {i j : V} (hi : i ∈ S) (hj : j ∉ S) (h : G.Adj i j) :
      j ∈ neighborhoodRing G S := by
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨?_, hj⟩⟩
    exact (G.mem_neighborFinset i j).mpr h
  by_cases hv : v ∈ S <;> by_cases hu : u ∈ S
  · norm_num [fixedRatio, hv, hu, hx.1 v hv, hx.1 u hu, marginal, rowKernel]
  · norm_num [fixedRatio, hv, hu, hx.1 v hv, hx.2 u (ring_of_adj hv hu hvu), marginal, rowKernel]
  · norm_num [fixedRatio, hv, hu, hx.2 v (ring_of_adj hu hv hvu.symm), hx.1 u hu, marginal,
      rowKernel]
  · by_cases h : v ∈ neighborhoodRing G S ∧ u ∈ neighborhoodRing G S
    · norm_num [fixedRatio, hv, hu, h, hx.2 v h.1, hx.2 u h.2, marginal, rowKernel]
    · cases x v <;> cases x u <;>
        norm_num [fixedRatio, hv, hu, h, centeredSpin, marginal, rowKernel]

/-- Before cyclic normalization the mass of the prescribed event is at
least the product of its marginals and the ratios on its fixed edges. -/
theorem pinned_mass (e : Equiv.Perm V) (he : ∀ v, G.Adj v (e v)) :
    (2 / 5 : ℝ) ^ S.card * (3 / 5 : ℝ) ^ (neighborhoodRing G S).card *
      (∏ v, fixedRatio G S v (e v)) ≤
    ∑ x : V → Bool, if Prescribed G S x then ∏ v, rowKernel (x v) (x (e v)) else 0 := by
  let E := Finset.univ.filter fun v ↦ v ∉ S ∧ e v ∉ S ∧
    ¬(v ∈ neighborhoodRing G S ∧ e v ∈ neighborhoodRing G S)
  have hf (v : V) (s : Bool) : 0 ≤ pinnedSite G S v s := by
    unfold pinnedSite marginal
    split_ifs <;> norm_num
  have hg (v : V) (h : v ∈ E ∨ e.symm v ∈ E) :
      0 ≤ ∑ s, pinnedSite G S v s * centeredSpin s := by
    have hv : v ∉ S := by
      rcases h with h | h
      · exact (Finset.mem_filter.mp h).2.1
      · simpa using (Finset.mem_filter.mp h).2.2.1
    rw [Fintype.sum_bool]
    by_cases hr : v ∈ neighborhoodRing G S <;>
      norm_num [pinnedSite, marginal, centeredSpin, hv, hr]
  have hratio : 0 ≤ ∏ v, fixedRatio G S v (e v) := by
    refine Finset.prod_nonneg fun v _ ↦ ?_
    unfold fixedRatio
    split_ifs <;> norm_num
  rw [← pinned_marginals G S]
  refine (mul_le_mul_of_nonneg_right (free_edges e E _ _ hf hg) hratio).trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : (∏ v, pinnedSite G S v (x v)) =
      if Prescribed G S x then ∏ v, marginal (x v) else 0 := by
    simp only [pinnedSite, Fintype.prod_ite_zero]
    exact if_congr (by simp only [forall_and, Prescribed]) rfl rfl
  rw [hprod]
  by_cases hx : Prescribed G S x
  · rw [ite_eq_left hx, ite_eq_left hx, ← Equiv.prod_comp e (fun v ↦ marginal (x v))]
    unfold E
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ pinned_transition G S hx (he v)
  · simp [hx]

end PEPSProofs.BiasConstant
