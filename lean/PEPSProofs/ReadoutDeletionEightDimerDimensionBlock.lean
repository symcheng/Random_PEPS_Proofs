import PEPSProofs.ReadoutDeletionEightDimerDimensionNative
import PEPSProofs.ReadoutDeletionEightDimerInactive

/-! The dimension-uniform ordinary dimer charge on both the full and
ball active sets. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.ReadoutGraphDimer

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

attribute [local instance] endpointClosedFintype

/-- The original ordinary dimer charge is uniform across active masks,
including pairs crossing the ball boundary. -/
theorem readoutCut_traced_dimer_tariff (P : ReadoutGraphDimer G) (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : V → Option (Fin 2)) (U : Finset V)
    (hL : h P.left = none) (hR : h P.right = none)
    (S : Finset P.outside.BoundaryEdge)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (hcL : Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i)
    (hcR : Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ReadoutCutRatioMoment (G := G) (D := D) P.sites q h U (U \ P.sites) (8 / 3)
      ((ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ)) ^ (4 / 3 : ℝ)) := by
  have hi' : i ≤ 3 := hij.trans hj
  have hj' : 1 ≤ j := hi.trans hij
  rcases em (P.left ∈ U) with hAL | hIL <;> rcases em (P.right ∈ U) with hAR | hIR
  · have hU : P.sites ⊆ U := by
      intro v hv
      simp only [ReadoutGraphDimer.sites, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hAL
      · exact hAR
    exact P.readoutCut_traced_dimer_core_moment_uniform hD S U hU
      hq hq₁ h hL hR hi hij hj hcL hcR hClosed
  · exact P.readoutCut_one_active_dimer_tariff hD hq hq₁ h U (by decide : (0 : Fin 2) ≠ 1)
      hAL hIR hL S hi hi' hj' hj hcL hClosed
  · have hC := P.readoutCut_one_active_dimer_tariff hD hq hq₁ h U (by decide : (1 : Fin 2) ≠ 0)
      hAR hIL hR S hj' hj hi hi' hcR hClosed
    have hSwap : EightDimerCertificate.dimerTariff j i = EightDimerCertificate.dimerTariff i j := by
      unfold EightDimerCertificate.dimerTariff
      rw [Nat.add_comm j i]
    rwa [hSwap] at hC
  · have hDisj : Disjoint U P.sites := by
      apply Finset.disjoint_left.mpr
      intro v hv hmem
      simp only [ReadoutGraphDimer.sites, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hIL hv
      · exact hIR hv
    have hC := readoutCut_inactive_block_moment (G := G) (D := D) P.sites U hDisj q h
      (by norm_num : (0 : ℝ) ≤ 8 / 3)
    have hTariff : (1 : ℝ) ≤ (EightDimerCertificate.dimerTariff i j : ℝ) := by
      interval_cases i <;> interval_cases j <;> norm_num [EightDimerCertificate.dimerTariff]
    have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
      exact_mod_cast ENNReal.ofReal_le_ofReal hTariff
    have hK := ENNReal.rpow_le_rpow hOne (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rw [ENNReal.one_rpow] at hK
    unfold ReadoutCutRatioMoment at hC ⊢
    exact hC.mono fun _ hMoment ↦ hMoment.trans hK

end PEPSProofs.ReadoutBorn.ReadoutGraphDimer
