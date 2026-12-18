import PEPSProofs.ReadoutDeletionEightPlanCore
import PEPSProofs.ReadoutDeletionEightPlanLeaf

/-! The same geometric core order supplies all four traced moments
needed in the near-half readout bound. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem readoutEight_leaf_target (B S C : Finset V) (hC : C ⊆ closedSupportNeighborhood G S) :
    (B \ C) \ (closedSupportNeighborhood G S \ C) = B ∩ componentExterior G S := by
  ext x
  have hW : x ∈ closedSupportNeighborhood G S ↔ x ∉ componentExterior G S := by
    rw [← componentExterior_compl_eq_closedSupport (G := G) S, Finset.mem_compl]
  have hCx := @hC x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

set_option maxHeartbeats 1000000 in
/-- Compile the geometric order into the full and ball core moments,
and remove the remaining neighborhood sites as leaves. -/
def ReadoutNearHalfCosts.ofCoreOrder (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2))
    (B S C : Finset V) (hSC : S ⊆ C) (hC : C ⊆ closedSupportNeighborhood G S)
    (order : ReadoutEightCoreOrder G ∅ C) :
    ReadoutNearHalfCosts (G := G) (D := D) q h B S C where
  fullCoreCost := order.tariff ^ (4 / 3 : ℝ)
  ballCoreCost := order.tariff ^ (4 / 3 : ℝ)
  fullLeafCost := (ENNReal.ofReal (131 / 100 : ℝ)) ^ (closedSupportNeighborhood G S \ C).card
  ballLeafCost := (ENNReal.ofReal (131 / 100 : ℝ)) ^ (closedSupportNeighborhood G S \ C).card
  fullCore := order.moment hD hq hq₁ _ _ (by simp) (fun _ _ ↦ rfl)
  ballCore := order.moment hD hq hq₁ _ _ (by simp)
    (fun v hv ↦ by simp [traceReadoutOn, hC hv])
  fullLeaf := by
    have hL := readoutEight_leaf_moment (G := G) hD hq hq₁ (fun _ ↦ none) (Finset.univ \ C) S C
      hSC Finset.sdiff_disjoint.symm (fun _ _ ↦ rfl)
    rwa [readoutEight_leaf_target Finset.univ S C hC, Finset.univ_inter] at hL
  ballLeaf := by
    have hL := readoutEight_leaf_moment (G := G) hD hq hq₁ (traceReadoutOn (closedSupportNeighborhood G S) h)
      (B \ C) S C hSC Finset.sdiff_disjoint.symm
      (fun v hv ↦ by simp [traceReadoutOn, (Finset.mem_sdiff.mp hv).1])
    rwa [readoutEight_leaf_target B S C hC] at hL

private theorem readoutEight_twice_half_power (x : ℝ≥0∞) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- After conditional Hölder, each core tariff and each leaf tariff
appears exactly once. The noise comparison remains the separate
factor in the original near-half support inequality. -/
theorem ReadoutNearHalfCosts.ofCoreOrder_combined (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2))
    (B S C : Finset V) (hSC : S ⊆ C) (hC : C ⊆ closedSupportNeighborhood G S)
    (order : ReadoutEightCoreOrder G ∅ C) :
    (ReadoutNearHalfCosts.ofCoreOrder hD hq hq₁ h B S C hSC hC order).combined =
      order.tariff * (ENNReal.ofReal (131 / 100 : ℝ)) ^ (closedSupportNeighborhood G S \ C).card := by
  simp only [ReadoutNearHalfCosts.combined, ReadoutNearHalfCosts.ofCoreOrder, ← ENNReal.rpow_mul]
  rw [show (4 / 3 : ℝ) * (3 / 8) = (1 / 2 : ℝ) by norm_num,
    readoutEight_twice_half_power, readoutEight_twice_half_power]

/-- The exact support bound from a geometric order, the traced
activity moment and the original exterior history weight. -/
theorem nearHalf_sharpExteriorContribution_bound_ofCoreOrder (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2) (h : V → Option (Fin 2))
    (B S C : Finset V) (v : V) (a : Fin 2) (hv : v ∈ S) (hFresh : h v = none)
    (hSC : S ⊆ C) (hC : C ⊆ closedSupportNeighborhood G S)
    (order : ReadoutEightCoreOrder G ∅ C) (A : ℝ≥0∞)
    (hAct : (∫⁻ x, deletionSharpActivity q h B S v a x ^ (4 : ℕ) ∂gaussianGraphLaw G D 2) ≤ A) :
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a)
      ∂gaussianGraphLaw G D 2) ≤
      (ENNReal.ofReal (((2 * q) ^ ((closedSupportNeighborhood G S) ∩ B).card)⁻¹) *
        (A ^ (1 / 4 : ℝ) * (order.tariff * (ENNReal.ofReal (131 / 100 : ℝ)) ^
          (closedSupportNeighborhood G S \ C).card))) *
        ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G D 2 := by
  have hq₂ : q < 1 := by linarith
  have h := nearHalf_sharpExteriorContribution_bound hq hq₁ (by omega : D ≠ 0) h B S C v a hv hFresh hSC hC
    (ReadoutNearHalfCosts.ofCoreOrder hD hq hq₂ h B S C hSC hC order) A hAct
  rwa [ReadoutNearHalfCosts.ofCoreOrder_combined] at h

end PEPSProofs.ReadoutBorn
