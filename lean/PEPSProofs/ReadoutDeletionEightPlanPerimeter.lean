import PEPSProofs.ReadoutDeletionEightPlanEdges
import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! Compare the actual deletion tariff with the perimeter weight used
by the local shape certificate. -/

open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The boundary tariff after charging every ordinary predecessor
edge. A separate factor pays for the bounded startup. -/
theorem ReadoutEightCoreOrder.tariff_le_perimeter {C : Finset V}
    (order : ReadoutEightCoreOrder G ∅ C) (hDegree : ∀ v, G.degree v = 4)
    (hc : order.allPredecessors) :
    order.tariff ≤
      (order.tally.startupFactor * (ENNReal.ofReal (41 / 40 : ℝ)) ^ (2 * order.tally.startupSites)) *
        ((ENNReal.ofReal (5273 / 5000 : ℝ)) ^ C.card *
          (ENNReal.ofReal (41 / 40 : ℝ)) ^ ((supportBoundaryCount G C : ℝ) / 2)) := by
  let t := order.tally
  let J := ENNReal.ofReal (41 / 40 : ℝ)
  let K := ENNReal.ofReal (5273 / 5000 : ℝ)
  let b := supportBoundaryCount G C
  have hJ : 1 ≤ J := by
    simpa only [J, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by norm_num : 1 ≤ (41 / 40 : ℝ))
  have hK : 1 ≤ K := by
    simpa only [K, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by norm_num : 1 ≤ (5273 / 5000 : ℝ))
  have hJ₀ : J ≠ 0 := ne_of_gt (zero_lt_one.trans_le hJ)
  have hJt : J ≠ ∞ := ENNReal.ofReal_ne_top
  have hPer : b + 2 * readoutEightInducedEdgeCount G C = 4 * C.card := by
    calc
      _ = ∑ v ∈ C, G.degree v := supportBoundaryCount_add_twice_internal G C
      _ = _ := by simp [hDegree, Nat.mul_comm]
  have hEd := order.inducedEdgeCount_le_of_empty (fun v ↦ (hDegree v).le) hc
  have hSites := order.tally_sites
  change t.startupSites + t.ordinarySites = C.card at hSites
  change readoutEightInducedEdgeCount G C ≤ t.ordinaryEdges + 4 * t.startupSites at hEd
  have hOrd : t.ordinarySites ≤ C.card := by omega
  have hPre : 2 * t.ordinarySites * 2 ≤ 2 * t.ordinaryEdges + 4 * t.startupSites + b := by omega
  have hPreR : (2 : ℝ) * t.ordinarySites * 2 ≤ 2 * (t.ordinaryEdges : ℝ) + 4 * (t.startupSites : ℝ) + b := by
    exact_mod_cast hPre
  have hR : (2 : ℝ) * t.ordinarySites ≤ (t.ordinaryEdges : ℝ) + 2 * t.startupSites + (b : ℝ) / 2 := by
    linarith
  have hJP : J ^ (2 * t.ordinarySites) ≤ J ^ t.ordinaryEdges * J ^ (2 * t.startupSites) *
      J ^ ((b : ℝ) / 2) := by
    rw [← ENNReal.rpow_natCast J (2 * t.ordinarySites), ← ENNReal.rpow_natCast J t.ordinaryEdges,
      ← ENNReal.rpow_natCast J (2 * t.startupSites), ← ENNReal.rpow_add _ _ hJ₀ hJt,
      ← ENNReal.rpow_add _ _ hJ₀ hJt]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact ENNReal.rpow_le_rpow_of_exponent_le hJ hR
  have hPow : K ^ t.ordinarySites ≤ K ^ C.card := pow_le_pow_right' hK hOrd
  have hBal := order.tariff_balance
  change order.tariff * J ^ t.ordinaryEdges =
    t.startupFactor * K ^ t.ordinarySites * J ^ (2 * t.ordinarySites) at hBal
  let X := (t.startupFactor * J ^ (2 * t.startupSites)) * (K ^ C.card * J ^ ((b : ℝ) / 2))
  have hBound : order.tariff * J ^ t.ordinaryEdges ≤ X * J ^ t.ordinaryEdges := by
    rw [hBal]
    refine (mul_le_mul' (mul_le_mul_of_nonneg_left hPow zero_le) hJP).trans_eq ?_
    unfold X
    ac_rfl
  have hCancel : J ^ t.ordinaryEdges * (J ^ t.ordinaryEdges)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow_ne_zero _ hJ₀) (ENNReal.pow_ne_top hJt)
  have hScaled := mul_le_mul_of_nonneg_right hBound (zero_le (a := (J ^ t.ordinaryEdges)⁻¹))
  rw [mul_assoc, mul_assoc, hCancel, mul_one, mul_one] at hScaled
  exact hScaled

/-- Uniform startup prefactor from one seed pair and at most two
additional startup sites. -/
def readoutEightCoreStartupPrefactor : ℝ≥0∞ :=
  readoutEightStartupDimerMoment ^ (3 / 4 : ℝ) *
    (readoutEightStartupSingletonMoment ^ (3 / 4 : ℝ)) ^ (2 : ℕ) *
    (ENNReal.ofReal (41 / 40 : ℝ)) ^ (8 : ℕ)

theorem readoutEightCoreStartupPrefactor_finite : readoutEightCoreStartupPrefactor < ∞ := by
  unfold readoutEightCoreStartupPrefactor
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) readoutEightStartupDimerMoment_finite.ne)
      (ENNReal.pow_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) readoutEightStartupSingletonMoment_finite.ne)))
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- The startup contribution is a fixed multiplicative factor when
the order is initialized by one square, as in the manuscript. -/
theorem ReadoutEightCoreOrder.tariff_le_perimeter_of_square_start {C : Finset V}
    (order : ReadoutEightCoreOrder G ∅ C) (hDegree : ∀ v, G.degree v = 4)
    (hc : order.allPredecessors) (hSeed : order.tally.seedPairs ≤ 1) (hSingle : order.tally.startupSingles ≤ 2) :
    order.tariff ≤ readoutEightCoreStartupPrefactor *
      ((ENNReal.ofReal (5273 / 5000 : ℝ)) ^ C.card *
        (ENNReal.ofReal (41 / 40 : ℝ)) ^ ((supportBoundaryCount G C : ℝ) / 2)) := by
  refine (order.tariff_le_perimeter hDegree hc).trans ?_
  have hStartup : 2 * order.tally.startupSites ≤ 8 := by
    unfold ReadoutEightCoreTally.startupSites
    omega
  have hSmall : 1 ≤ readoutEightStartupSingletonMoment := le_max_left _ _
  have hBig : 1 ≤ readoutEightStartupDimerMoment := hSmall.trans (le_max_left _ _)
  have hJ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (41 / 40 : ℝ) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by norm_num : 1 ≤ (41 / 40 : ℝ))
  have hSmall' := ENNReal.rpow_le_rpow hSmall (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hBig' := ENNReal.rpow_le_rpow hBig (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [ENNReal.one_rpow] at hSmall' hBig'
  unfold ReadoutEightCoreTally.startupFactor readoutEightCoreStartupPrefactor
  have hSeed' : (readoutEightStartupDimerMoment ^ (3 / 4 : ℝ)) ^ order.tally.seedPairs ≤
      readoutEightStartupDimerMoment ^ (3 / 4 : ℝ) := by
    simpa only [pow_one] using pow_le_pow_right' hBig' hSeed
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul' (mul_le_mul' hSeed' (pow_le_pow_right' hSmall' hSingle))
      (pow_le_pow_right' hJ hStartup)) zero_le

end PEPSProofs.ReadoutBorn
