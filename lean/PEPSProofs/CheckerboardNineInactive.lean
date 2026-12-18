import PEPSProofs.CheckerboardNinePairPrice
import PEPSProofs.CheckerboardNineProjection
import PEPSProofs.ReadoutDeletionEightDimerInactive

/-! If a site lies outside the ball, its bond supplies a closed leg at its partner. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ} {H : Finset V} {y : H → Fin 2} {B R W : Finset V}

theorem Fourth.off_ball {w : V} (hw : w ∉ B) {k : ℝ≥0∞}
    (h : Fourth G D H y B (insert w R) W k) : Fourth G D H y B R W k := by
  intro E hE he
  have hb : B ∩ (Finset.univ \ R) = B ∩ (Finset.univ \ insert w R) := by
    ext z
    by_cases hz : z = w <;> simp [hz, hw]
  refine le_trans (le_of_eq (lintegral_congr ?_)) (h E hE
    (deletionExteriorWeight_mono (Finset.sdiff_subset_sdiff_right _ (Finset.subset_insert _ _)) he))
  intro z
  rw [CheckerboardDirect.factor_eq, CheckerboardDirect.factor_eq, hb]

attribute [local instance] ReadoutGraphDimer.endpointClosedFintype

theorem inactive_end (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2) (B R : Finset V)
    (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (a b : Fin 2) (hab : a ≠ b) (hw : (P.vertex b).val ∉ B)
    {i : ℕ} (hi : 1 ≤ i)
    (hc : Fintype.card (P.RestrictedEndpointBoundary a (fun e ↦ e ∈ S)) = i)
    (hf : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R)
    (hr : Disjoint R P.sites) :
    Fourth G D H y B R (R ∪ P.sites)
      (ENNReal.ofReal (inverseFourth (dim i (mark H (P.vertex a).val) * 9 : ℕ))) := by
  let v := (P.vertex a).val
  let w := (P.vertex b).val
  have hs : P.sites = {v, w} := by
    fin_cases a <;> fin_cases b <;> first | contradiction | rfl | exact Finset.pair_comm _ _
  have hvw : v ≠ w := fun h ↦ hab (P.vertex.injective (Subtype.ext h))
  have hv : v ∉ R := fun h ↦ Finset.disjoint_left.mp hr h (by simp [hs])
  let T := Finset.univ \ insert w R
  obtain ⟨F, hF, hClosed⟩ := P.inactivePartner_closedLegs hab T (by simp [T, w]) S
    (fun e he z hz h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (hf e he z hz)))
  rw [hc] at hF
  have hlegs : ReadoutEightClosedLegs G v (insert w R) F := by
    intro e he
    obtain ⟨u, hn, hu, h⟩ := hClosed e he
    exact ⟨u, hn, by simpa only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hu, h⟩
  have ht := fourth_closed hD H y B v (by simp [hvw, hv]) F hlegs (by omega)
  apply Fourth.off_ball hw
  rw [show R ∪ P.sites = insert v (insert w R) by rw [hs, Finset.union_insert, Finset.union_singleton]]
  rw [Finset.union_singleton, hF] at ht
  change Fourth G D H y B (insert w R) (insert v (insert w R))
    (ENNReal.ofReal (inverseFourth (dim i (mark H v) * 9 : ℕ)))
  by_cases h : v ∈ H <;> simpa [mark, h, dim, pow_succ, mul_assoc] using ht

omit [Fintype V] [DecidableRel G.Adj] in
theorem mark_inter (P : ReadoutGraphDimer G) (H : Finset V) :
    (P.sites ∩ H).card = mark H P.left + mark H P.right := by
  have h := G.ne_of_adj P.adjacent
  rw [ReadoutGraphDimer.sites, ← Finset.singleton_union, Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint ((show Disjoint ({P.left} : Finset V) {P.right} by
      simpa using h).mono Finset.inter_subset_left Finset.inter_subset_left)]
  have he (v : V) : (({v} : Finset V) ∩ H).card = mark H v := by
    by_cases hv : v ∈ H <;> simp [mark, hv]
  rw [he, he]

theorem pay_inactive {i j m n : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hm : m ≤ 1) (hmn : m ≤ n)
    (h : Fourth G D H y B R W (ENNReal.ofReal (inverseFourth (dim i m * 9 : ℕ))))
    (ht : Fourth G D ∅ (fun _ ↦ 0) Finset.univ R W
      (readoutDimerDimensionMoment (dim i 0) (dim j 0) 9 4)) :
    Paid G D H y B R W (blockFee 2 (i + j + 1) n) := by
  refine Paid.mono (k := blockFee 2 (i + j + 1) m) ⟨_, _, h, ht, ?_⟩ ?_
  · rw [mul_comm]
    exact inactive_price hi hi' hj hj' hm
  unfold blockFee
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmn) (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardNine
