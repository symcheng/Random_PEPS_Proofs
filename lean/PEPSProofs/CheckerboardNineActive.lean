import PEPSProofs.CheckerboardNineInactive
import PEPSProofs.CheckerboardNineReduction

/-! Separate the actual two-active-site cut estimate from the protocol and the numerical certificate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ} {H : Finset V} {y : H → Fin 2} {B R W : Finset V}

attribute [local instance] ReadoutGraphDimer.endpointClosedFintype

/-- A single denominator with both sites active. Its exterior weight is arbitrary.
Each endpoint has one physical row if measured, and two otherwise. -/
def ActiveCut (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop :=
  ∀ (H : Finset V) (y : H → Fin 2) (B R : Finset V)
    (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge) (i j : ℕ),
    P.sites ⊆ B → Disjoint R P.sites →
    1 ≤ i → i ≤ j → j ≤ 3 → mark H P.left + mark H P.right ≤ 1 →
    Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i →
    Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j →
    (∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R) →
    Fourth G D H y B R (R ∪ P.sites) (readoutDimerDimensionMoment
      ((2 - mark H P.left) * D ^ i) ((2 - mark H P.right) * D ^ j) D 4)

theorem Fourth.weaken {k l : ℝ≥0∞} (h : Fourth G D H y B R W k)
    (hk : k ≤ l) : Fourth G D H y B R W l := by
  exact fun E hE he ↦ (h E hE he).trans (mul_le_mul' hk le_rfl)

theorem active_min (hD : 9 ≤ D) (ha : ActiveCut G D)
    (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (hc : Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i)
    (hd : Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j)
    (hf : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R)
    (hr : Disjoint R P.sites) (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (hB : P.sites ⊆ B) (hm : mark H P.left + mark H P.right ≤ 1) :
    Fourth G D H y B R (R ∪ P.sites)
      (readoutDimerDimensionMoment (dim i (mark H P.left)) (dim j (mark H P.right)) 9 4) := by
  refine (ha H y B R P S i j hB hr hi hij hj hm hc hd hf).weaken ?_
  exact reduce_to_nine hi (hi.trans hij) hm (by unfold dim; gcongr)
    (by unfold dim; gcongr) hD

theorem dimer_of_active (hD : 9 ≤ D) (ha : ActiveCut G D) (H : Finset V)
    (y : H → Fin 2) (B : Finset V) (hH : ∀ x ∈ H, ∀ z ∈ H, ¬G.Adj x z) :
    DimerBound G D H y B := by
  intro R P S i j hi hij hj hc hd hf hr
  have hm : mark H P.left + mark H P.right ≤ 1 := by
    by_cases hl : P.left ∈ H
    · have h : P.right ∉ H := fun h ↦ hH _ hl _ h P.adjacent
      simp [mark, hl, h]
    by_cases h : P.right ∈ H <;> simp [mark, hl, h]
  have ht := active_min hD ha P S hi hij hj hc hd hf hr ∅ (fun _ ↦ 0) Finset.univ
    (Finset.subset_univ _) (by simp [mark])
  simp only [mark, Finset.notMem_empty, ↓reduceIte] at ht
  rw [mark_inter]
  by_cases hR : P.right ∈ B
  · by_cases hL : P.left ∈ B
    · have hb := active_min hD ha P S hi hij hj hc hd hf hr H y B
        (by simp [ReadoutGraphDimer.sites, Finset.insert_subset_iff, hL, hR]) hm
      refine ⟨_, _, hb, ht, ?_⟩
      rw [mul_comm]
      exact active_price hi (hij.trans hj) (hi.trans hij) hj hm
    have hb := inactive_end hD H y B R P S 1 0 (by decide) hL (hi.trans hij) hd hf hr
    rw [readoutDimerDimensionMoment_swap] at ht
    rw [Nat.add_comm i j]
    exact pay_inactive (hi.trans hij) hj hi (hij.trans hj) (by rw [P.vertex_one]; omega)
      (by rw [P.vertex_one]; omega) hb ht
  have hb := inactive_end hD H y B R P S 0 1 (by decide) hR hi hc hf hr
  exact pay_inactive hi (hij.trans hj) (hi.trans hij) hj (by rw [P.vertex_zero]; omega)
    (by rw [P.vertex_zero]; omega) hb ht

open TNLean.PEPS (torusGraph)

theorem input_of_active (hD : 9 ≤ D)
    (ha : ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)], 4 ≤ n →
      ActiveCut (torusGraph n n) D) : DimerInput D := by
  intro n _ _ _ H y v r hr _ hk
  apply dimer_of_active hD (ha n (le_trans (by decide : 4 ≤ 100) hr.1))
  exact fun x hx z hz ↦ hk x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz)

end PEPSProofs.ReadoutBorn.CheckerboardNine
