import PEPSProofs.AmplitudeFinitePowersCorrection

/-! Local insertion determinants. Group the two expansions by their joint support before taking absolute values. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

variable {V : Type*} [DecidableEq V] {S B : Finset V} {v : V}

def response (z w : Finset V → ℝ) (v : V) (B : Finset V) :=
  z B * w (B.erase v) - z (B.erase v) * w B

def pairTerms (S : Finset V) := S.powerset ×ˢ S.powerset

def oriented (z w : Finset V → ℝ) (v : V) (p : Finset V × Finset V) :=
  let r := patchCoeff z p.1 * patchCoeff w p.2
  (if v ∈ p.2 then 0 else r) - (if v ∈ p.1 then 0 else r)

theorem oriented_abs (z w : Finset V → ℝ) (v : V) (p : Finset V × Finset V) :
    |oriented z w v p| ≤ |patchCoeff z p.1 * patchCoeff w p.2| := by
  unfold oriented
  split_ifs <;> simp <;> positivity

theorem erase_expansion (z : Finset V → ℝ) (B : Finset V) (v : V) :
    z (B.erase v) = ∑ A ∈ B.powerset, if v ∈ A then 0 else patchCoeff z A := by
  have he : (B.erase v).powerset = B.powerset.filter fun A ↦ v ∉ A := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [norm_eq_sum_patchCoeff z, he, Finset.sum_filter]
  simp only [ite_not]

theorem response_sum (z w : Finset V → ℝ) (v : V) (B : Finset V) :
    response z w v B = ∑ p ∈ pairTerms B, oriented z w v p := by
  rw [response, erase_expansion w, erase_expansion z, norm_eq_sum_patchCoeff z B,
    norm_eq_sum_patchCoeff w B, Finset.sum_mul_sum, Finset.sum_mul_sum,
    pairTerms, Finset.sum_product, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp [oriented, mul_ite, ite_mul]

theorem pairs_below (hb : B ⊆ S) :
    ((pairTerms S).filter fun p ↦ p.1 ∪ p.2 ⊆ B) = pairTerms B := by
  ext p
  simp only [pairTerms, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.union_subset_iff]
  exact ⟨And.right, fun h ↦ ⟨⟨h.1.trans hb, h.2.trans hb⟩, h⟩⟩

theorem response_group (z w : Finset V → ℝ) (v : V) (hb : B ⊆ S) :
    patchCoeff (response z w v) B =
      ∑ p ∈ pairTerms S with p.1 ∪ p.2 = B, oriented z w v p := by
  refine patchCoeff_eq_sum_exact_support _ _ (pairTerms S)
    (fun p ↦ p.1 ∪ p.2) (oriented z w v) fun C hc ↦ ?_
  rw [pairs_below (hc.trans hb), response_sum]

theorem response_restrict (z w : Finset V → ℝ) (v : V) (S : Finset V)
    (cost : Finset V → ℕ) (k : ℕ)
    (h : ∀ B ⊆ S, cost B < k → ∀ C ⊆ B, response z w v C = 0) :
    response z w v S =
      ∑ p ∈ pairTerms S with k ≤ cost (p.1 ∪ p.2), oriented z w v p := by
  rw [norm_eq_sum_patchCoeff (response z w v) S]
  have hh : (∑ B ∈ S.powerset, patchCoeff (response z w v) B) =
      ∑ B ∈ S.powerset with k ≤ cost B, patchCoeff (response z w v) B := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro B hb hn
    have hl : cost B < k := lt_of_not_ge fun hc ↦ hn (Finset.mem_filter.mpr ⟨hb, hc⟩)
    exact Finset.sum_eq_zero fun C hc ↦ by
      rw [h B (Finset.mem_powerset.mp hb) hl C (Finset.mem_powerset.mp hc), mul_zero]
  rw [hh]
  refine Eq.trans (b := ∑ B ∈ S.powerset with k ≤ cost B,
      ∑ p ∈ pairTerms S with p.1 ∪ p.2 = B, oriented z w v p) ?_ ?_
  · exact Finset.sum_congr rfl fun B hb ↦ response_group z w v
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1)
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_powerset, pairTerms, Finset.mem_product,
    Finset.union_subset_iff]
  tauto

end PEPSProofs.AmplitudeFinitePowers
