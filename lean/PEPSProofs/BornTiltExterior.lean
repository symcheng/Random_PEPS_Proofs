import PEPSProofs.BornTiltLocalization
import PEPSProofs.BornTiltSymmetry
import PEPSProofs.ProjectedFillLaw

/-! Localization of the normalized sharp Born tilt on the original Gaussian law. -/

open MeasureTheory ManyBody
open PEPSProofs.FrontierFive (Cut)
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Every retained-set contraction of a fixed sharp history is positive
almost surely. Relating repeated rows to the padded projection preserves
the original Gaussian samples and supplies an explicit positive scale. -/
theorem gaussianGraph_bornDefect_ae_pos (hD : D ≠ 0) (hp : p ≠ 0)
    (H : Finset V) (y : H → Fin p) :
    ∀ᵐ x ∂gaussianGraphLaw G D p, ∀ U : Finset V,
      0 < partialContraction (bornDefectRows (gaussianGraphRows x) H y) U := by
  let _ : NeZero p := ⟨hp⟩
  let c : Cut G := ⟨H, ∅, by simp⟩
  let φ (v : c.removed) (a : Fin p) : ℂ := if a = y v then 1 else 0
  have hφ (v : c.removed) : ∑ a, Complex.normSq (φ v a) = 1 := by
    simp only [φ, apply_ite Complex.normSq, Complex.normSq_one, Complex.normSq_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpℂ : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  filter_upwards [c.projectedGaussianPartialContraction_ae_pos φ hφ (D := D) hD] with x hx
  intro U
  let A := gaussianGraphRows x
  let B := c.projectedSiteRows A φ
  let k (v : V) : ℝ := if v ∈ H ∧ v ∈ U then p else 1
  have hsite : activityOperators (bornDefectRows A H y) U =
      fun v ↦ (k v : ℂ) • activityOperators B U v := by
    funext v
    by_cases hv : v ∈ U
    · by_cases hH : v ∈ H
      · ext i j
        have hGram := c.projectedSiteGram_removed A φ ⟨v, hH⟩ i j
        have hrow (s : SiteIndex G D v) : ∑ a, star (φ ⟨v, hH⟩ a) * A v a s = A v (y ⟨v, hH⟩) s := by
          simp only [φ, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hrow i, hrow j] at hGram
        simp only [activityOperators, hv, ite_true, Matrix.smul_apply, smul_eq_mul, k, hH, and_self,
          Complex.ofReal_natCast, B, hGram, bornDefectRows_gram hp A H y ⟨v, hH⟩, ← mul_assoc,
          mul_inv_cancel₀ hpℂ, one_mul, Complex.star_def]
      · have hB : B v = A v := c.projectedSiteRows_remaining A φ ⟨v, hH⟩
        simp [activityOperators, hv, bornDefectRows, activeGram, hH, k, hB]
    · simp [activityOperators, hv, k]
  have hscale : partialContraction (bornDefectRows A H y) U =
      (∏ v, k v) * partialContraction B U := by
    simp only [partialContraction, hsite, doubleContraction, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, ← Finset.mul_sum, ← Complex.ofReal_prod, Complex.re_ofReal_mul, mul_div_assoc]
  change 0 < partialContraction (bornDefectRows A H y) U
  rw [hscale]
  refine mul_pos (Finset.prod_pos fun v _ ↦ ?_) (hx U)
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold k
  split <;> positivity

set_option maxHeartbeats 800000 in
/-- On `V \ S` the Born tilt is fixed by the exterior coordinates, has mean
one, and is the exterior factor in the full-network tilt telescope. -/
theorem gaussianGraph_bornTilt_localize (hD : D ≠ 0) (hp : 1 < p)
    (H S : Finset V) (y : H → Fin p) (P : ℕ → Finset V) (n : ℕ)
    (hstart : P 0 = Finset.univ \ S) (hend : P n = Finset.univ) :
    let μ := gaussianGraphLaw G D p
    let W := fun x : gaussianGraphSamples G D p ↦ bornTiltWeight (gaussianGraphRows x) H (Finset.univ \ S) y
    Integrable W μ ∧ (∫ x, W x ∂μ) = 1 ∧
    (∀ x x' : gaussianGraphSamples G D p, (∀ v ∉ S, x v = x' v) → W x = W x') ∧
    ∀ᵐ x ∂μ,
      let A := gaussianGraphRows x
      let B := bornDefectRows A H y
      bornTiltWeight A H Finset.univ y = W x * ∏ i ∈ Finset.range n,
        (partialContraction B (P (i + 1)) / partialContraction B (P i)) /
          (partialContraction A (P (i + 1)) / partialContraction A (P i)) := by
  intro μ W
  obtain ⟨hInt, hMean⟩ := gaussianGraph_bornTiltWeight_integral (G := G) hD hp H (Finset.univ \ S) y
  refine ⟨hInt, hMean, ?_, ?_⟩
  · intro x x' heq
    have hRows (v : V) (hv : v ∈ Finset.univ \ S) : gaussianGraphRows x v = gaussianGraphRows x' v := by
      funext s i
      simp only [gaussianGraphRows, heq v (Finset.mem_sdiff.mp hv).2]
    have hDen := partialContraction_eq_of_rows_on (gaussianGraphRows x) (gaussianGraphRows x') _ hRows
    have hNum : partialContraction (bornDefectRows (gaussianGraphRows x) H y) (Finset.univ \ S) =
        partialContraction (bornDefectRows (gaussianGraphRows x') H y) (Finset.univ \ S) := by
      apply partialContraction_eq_of_rows_on
      intro v hv
      funext s
      simp only [bornDefectRows, hRows v hv]
    dsimp only [W, bornTiltWeight]
    rw [hNum, hDen]
  · filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp,
        gaussianGraph_bornDefect_ae_pos hD (by omega : p ≠ 0) H y] with x hA hB
    dsimp only [W, bornTiltWeight]
    simpa only [hstart, hend] using bornTilt_factor_prefix (gaussianGraphRows x)
      (bornDefectRows (gaussianGraphRows x) H y) P n (fun i _ ↦ (hA (P i)).ne')
        (fun i _ ↦ (hB (P i)).ne')

end PEPSProofs.ReadoutBorn
