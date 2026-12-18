import PEPSProofs.StripLogBudget
import PEPSProofs.StripLogRestoration
import PEPSProofs.TorusPrefixCost

/-! Log norm per site on the full square torus (`thm:striplog`). -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)

namespace PEPSProofs.StripLog

open TorusArithmetic (materializeActivityOperators run_materializeActivityOperators realPower run_realPower)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Restore the log norm using the midpoint of the unconditioned restoration
bound. The final scalar cost counts evaluation of the logarithms. -/
noncomputable def evaluateLogNorm (A : SquareTorusRows L 2 2) : Arithmetic ℝ := do
  let b := logarithmicWidth L
  let S := separatorSites L b
  let entries ← materializeActivityOperators A (Finset.univ \ S)
  let z ← evaluateSeparatedStrips diagonalLeg (tailSiteRows (fun v q ↦ entries (v, q)) b)
  let scale ← realPower 2 (L * L)
  WriterT.mk (Real.log (scale * z.re) - (S.card : ℝ) * Real.log 2 / 2, Multiplicative.ofAdd 6)

theorem evaluateLogNorm_value (A : SquareTorusRows L 2 2) :
    (evaluateLogNorm A).run.1 = restoredLogNormEstimate A (separatorSites L (logarithmicWidth L)) := by
  have hw : 0 < logarithmicWidth L := logarithmicWidth_pos (NeZero.pos L)
  simp only [evaluateLogNorm, run_bind, run_materializeActivityOperators, run_realPower, WriterT.run_mk,
    evaluateTorusActivityStrip_eq _ _ hw, restoredLogNormEstimate, partialContraction,
    TorusVertex, Fintype.card_prod, ZMod.card, Nat.cast_ofNat]
  congr 1
  · congr 1
    have hscale : (2 : ℝ) ^ Fintype.card (ManyBody.Edge (torusGraph L L)) ≠ 0 := by positivity
    field_simp [hscale]
  · norm_num

theorem evaluateLogNorm_cost (A : SquareTorusRows L 2 2) :
    (evaluateLogNorm A).run.2.toAdd ≤ 2500 * (L * L) ^ 9 := by
  let N := L * L
  let b := logarithmicWidth L
  let a := torusPairedOperator (activityOperators A (Finset.univ \ separatorSites L b))
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos L) (NeZero.pos L))
  have hs := stripSweepCost_le a (Fact.out : 2 < L)
  change ((tailSiteRows a b).map (fun rows ↦ stripCount L (rows.length + 1) 4 + 1)).sum ≤ 400 * N ^ 9 at hs
  simp only [evaluateLogNorm, run_bind, run_materializeActivityOperators, run_evaluateSeparatedStrips,
    run_realPower, WriterT.run_mk, Fintype.card_prod, Fintype.card_fin]
  change N * 2 ^ 8 * (3 * 2 + 2) +
      (((tailSiteRows a b).map (fun rows ↦ stripCount L (rows.length + 1) 4 + 1)).sum + (N + 6)) ≤ 2500 * N ^ 9
  have hn : N ≤ N ^ 9 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 9 by decide)
  have ho : 1 ≤ N ^ 9 := hN.trans hn
  omega

/-- For the original centered Gaussian law on a square torus of side at
least three and p = D = 2, a deterministic estimator achieves the stated
error per site with failure probability at most η. The two constants in the
error bound and the polynomial operation count are explicit. -/
theorem stripLog {η : ℝ} (hη : 0 < η) (_hη1 : η < 1) :
    let N := L * L
    (∀ A : SquareTorusRows L 2 2, (evaluateLogNorm A).run.2.toAdd ≤ 2500 * N ^ 9) ∧
    (gaussianGraphLaw (torusGraph L L) 2 2).real {x |
      |(evaluateLogNorm (gaussianGraphRows x)).run.1 - Real.log (graphSquaredNorm (gaussianGraphRows x))| / (N : ℝ) >
        2 / Real.log (N : ℝ) + Real.log (2 / η) / (N : ℝ)} ≤ η := by
  dsimp only
  refine ⟨evaluateLogNorm_cost, ?_⟩
  let N := L * L
  let S := separatorSites L (logarithmicWidth L)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.mul_pos (NeZero.pos L) (NeZero.pos L))
  have hS : (S.card : ℝ) / (N : ℝ) ≤ 4 / Real.log (N : ℝ) := separatorDensity_le (Fact.out : 2 < L)
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at h
    exact h
  have hbound : ((S.card : ℝ) * Real.log 2 / 2 + Real.log (2 / η)) / (N : ℝ) ≤
      2 / Real.log (N : ℝ) + Real.log (2 / η) / (N : ℝ) := by
    rw [add_div]
    apply add_le_add_left
    calc
      _ ≤ ((S.card : ℝ) * 1 / 2) / (N : ℝ) := by gcongr
      _ = ((S.card : ℝ) / (N : ℝ)) / 2 := by ring
      _ ≤ (4 / Real.log (N : ℝ)) / 2 := by gcongr
      _ = _ := by ring
  have h := restoredLogNormEstimate_error (G := torusGraph L L) (D := 2) (p := 2)
    (by decide) (by decide) S hη
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro x hx
  rw [Set.mem_ofPred_eq, evaluateLogNorm_value] at hx
  rw [Set.mem_ofPred_eq]
  exact (div_lt_div_iff_of_pos_right hN).mp (hbound.trans_lt hx)

end PEPSProofs.StripLog
