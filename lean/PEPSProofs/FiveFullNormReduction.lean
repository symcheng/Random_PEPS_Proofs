import PEPSProofs.FiveFullReadout
import PEPSProofs.CircuitNorm

/-! Norm estimation from the single-site response supplied by deletion. -/

namespace PEPSProofs

open MeasureTheory
open TNLean.PEPS (torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

private theorem prefixRadiusFactor_mul_le (K β n : ℝ) (hn : 1 ≤ n) :
    prefixRadiusFactor (K * n) β ≤ n * prefixRadiusFactor K β := by
  unfold prefixRadiusFactor
  apply max_le
  · exact hn.trans (le_mul_of_one_le_right (zero_le_one.trans hn) (le_max_left _ _))
  · rw [show 2 * (K * n) * (4 + 8 / (Real.exp 1 * β)) =
      n * (2 * K * (4 + 8 / (Real.exp 1 * β))) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hn)

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The single-site bound gives a deterministic relative approximation of the
actual squared norm. The prefactor displayed here is independent of `L`. -/
theorem fiveFull_norm_of_singleSite (hp : 2 ≤ p) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (hconn : (torusGraph L L).Connected) (hsite : FiveFullSingleSiteDecay L p C β) :
    let N := L * L
    let K := ((p : ℝ) / (p - 1)) * C
    let exponent := 64 * Real.log 5 / β
    ∃ evaluate : SquareTorusRows L 5 p → Arithmetic ℝ,
      Circuit.NormEval evaluate ∧
      (∀ A, ((evaluate A).run.2.toAdd : ℝ) ≤
        ((6 * p + 27) * (5 : ℝ) ^ (64 : ℕ) * prefixRadiusFactor K β ^ exponent) *
          N * ((N : ℝ) / (ε * η)) ^ (2 * exponent)) ∧
      (gaussianGraphLaw (torusGraph L L) 5 p).real {x |
        |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)| >
          ε * graphSquaredNorm (gaussianGraphRows x)} ≤ η := by
  let N := L * L
  let K := ((p : ℝ) / (p - 1)) * C
  let exponent := 64 * Real.log 5 / β
  let x := (N : ℝ) / (ε * η)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hC' : 0 < (N : ℝ) * C := mul_pos (zero_lt_one.trans_le hN) hC
  have hloc := fiveFull_prefixLocality_of_singleSite (by omega : 1 < p) hC.le hβ.le hconn hsite
  obtain ⟨evaluate, hcircuit, hcount, hprob⟩ := thmA_regular_torus (D := 5) (by decide) hp
    hC' hβ hε hε1 hη hη1 hloc
  refine ⟨evaluate, hcircuit, fun A ↦ (hcount A).trans ?_, hprob⟩
  have hexp : 0 ≤ exponent := by
    dsimp only [exponent]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hβ.le
  have hNx : (N : ℝ) ≤ x := by
    apply (le_div_iff₀ (mul_pos hε hη)).2
    have he : ε * η ≤ 1 := by simpa using mul_le_mul hε1.le hη1.le hη.le (zero_le_one : (0 : ℝ) ≤ 1)
    simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)
  have hR : 0 ≤ prefixRadiusFactor K β := zero_le_one.trans (le_max_left _ _)
  have hfactor : prefixRadiusFactor (((p : ℝ) / (p - 1)) * (N * C)) β ^ exponent ≤
      (N : ℝ) ^ exponent * prefixRadiusFactor K β ^ exponent := by
    rw [show ((p : ℝ) / (p - 1)) * (N * C) = K * N by dsimp only [K]; ring]
    rw [← Real.mul_rpow (zero_le_one.trans hN) hR]
    exact Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) (prefixRadiusFactor_mul_le K β N hN) hexp
  change ((6 * (p : ℝ) + 27) * (5 : ℝ) ^ (64 : ℕ) *
    prefixRadiusFactor (((p : ℝ) / (p - 1)) * (N * C)) β ^ exponent) * N * x ^ exponent ≤ _
  calc
    _ ≤ ((6 * (p : ℝ) + 27) * 5 ^ (64 : ℕ) * (x ^ exponent * prefixRadiusFactor K β ^ exponent)) *
        N * x ^ exponent := by
      have hNx' := Real.rpow_le_rpow (zero_le_one.trans hN) hNx hexp
      gcongr
      exact hfactor.trans (mul_le_mul_of_nonneg_right hNx' (Real.rpow_nonneg hR _))
    _ = _ := by
      rw [two_mul, Real.rpow_add (zero_lt_one.trans_le (hN.trans hNx))]
      ring

end PEPSProofs
