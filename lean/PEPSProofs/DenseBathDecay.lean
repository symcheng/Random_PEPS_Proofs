import PEPSProofs.BornTiltEstimate
import PEPSProofs.DenseBathNormApproximation
import PEPSProofs.DenseBathProjectedLogMoment
import PEPSProofs.DenseBathSupportWeight

/-! Convert the fractional cross-ratio estimate to the logarithmic one.
The empty history recovers the original Gaussian law. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The tilted ensemble with no prescribed outcomes is the original law. -/
theorem gaussianGraphBornTilt_empty_eq (hD : D ≠ 0) (hp : 1 < p) (y : (∅ : Finset V) → Fin p) :
    gaussianGraphBornTilt (G := G) (D := D) ∅ y = gaussianGraphLaw G D p := by
  let μ := gaussianGraphLaw G D p
  have h (A : SiteRows G D p) : bornDefectRows A ∅ y = A := by
    funext v s
    simp [bornDefectRows]
  have hDensity : (fun z : gaussianGraphSamples G D p ↦
      ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) ∅ Finset.univ y)) =ᵐ[μ]
        fun _ ↦ 1 := by
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with z hz
    rw [bornTiltWeight, h, div_self (hz _).ne', ENNReal.ofReal_one]
  change μ.withDensity _ = μ
  rw [withDensity_congr_ae hDensity]
  exact withDensity_one

/-- Reuse the log-from-cross-ratio bound under the original Born tilt.
Both holes may be projected. -/
theorem denseBath_logDecay_of_fractional
    (hD : D ≠ 0) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U : Finset V) (v w : V) {s β C B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hβ : 0 < β) (hC : 0 ≤ C) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    let A := (2 : ℝ) ^ s * C
    Integrable (fun z ↦ |Q z - 1| ^ s) ν →
    (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * Real.exp (-β * (G.dist v w : ℝ)) →
    MemLp (fun z ↦ |Real.log (Q z)|) 2 ν →
    (∫ z, |Real.log (Q z)| ^ (2 : ℝ) ∂ν) ≤ B →
    Integrable (fun z ↦ |Real.log (Q z)|) ν ∧
      (∫ z, |Real.log (Q z)| ∂ν) ≤
        (A + B ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) * Real.exp (-(β / 2) * (G.dist v w : ℝ)) := by
  intro ν Q A hFrac hBound hLog hB
  let _ : IsProbabilityMeasure ν := gaussianGraphBornTilt_isProbabilityMeasure hD hp H y
  have h₁ : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine ⟨hLog.integrable h₁, ?_⟩
  have hF : (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * Real.exp (-β) ^ G.dist v w := by
    rw [← Real.exp_nat_mul, mul_comm (G.dist v w : ℝ) (-β)]
    exact hBound
  have hLog₂ : MemLp (fun z ↦ |Real.log (Q z)|) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact hLog
  have h := integral_abs_log_le_crossRatio_geometric ν Q (measurable_bornDefectCrossRatio K a U v w)
    hs hs₁ (by norm_num : 1 < (2 : ℝ)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ.le))
    hC (G.dist v w) hFrac hLog₂ hF hB
  have hRate : (Real.exp (-β) ^ (1 / 2 : ℝ)) ^ G.dist v w =
      Real.exp (-(β / 2) * (G.dist v w : ℝ)) := by
    rw [← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [A, hRate, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using h

section Torus

/-- Transfer a uniform fractional bound to logarithmic decay for any
family of measured sets. The profile only enters through the input bound. -/
theorem denseBath_profile_log_decay {D p : ℕ} {s ρ : ℝ}
    (P : ∀ L : ℕ, [NeZero L] → [Fact (1 < L)] → [Fact (2 < L)] →
      Finset (TorusVertex L L) → Prop)
    (hD₀ : D ≠ 0) (hp : 1 < p) (hs₀ : 0 < s) (hs₁ : s < 1) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hFrac : ∃ F : ℝ, 0 < F ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        P L K →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
            (∫ z, |Q z - 1| ^ s ∂ν) ≤ F * ρ ^ G.dist v w) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        P L K →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Real.log (Q z)|) ν ∧
            (∫ z, |Real.log (Q z)| ∂ν) ≤ C * Real.exp (-β * (G.dist v w : ℝ)) := by
  obtain ⟨F, hF, hf⟩ := hFrac
  let β₀ := -Real.log ρ
  let B := (denseBathCrossRatioLogMomentBound p 2).toReal
  let A := (2 : ℝ) ^ s * F
  have hβ₀ : 0 < β₀ := neg_pos.mpr (Real.log_neg hρ hρ₁)
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hF
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨A + B ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ), β₀ / 2, by positivity, by positivity, ?_⟩
  intro L _ _ _ H K y a hBath U v w hvw hv hw G ν Q
  obtain ⟨hFrac, hBound⟩ := hf L H K y a hBath U v w hvw hv hw
  have hExp : ρ ^ G.dist v w = Real.exp (-β₀ * (G.dist v w : ℝ)) := by
    rw [show -β₀ = Real.log ρ by simp [β₀], mul_comm, Real.exp_nat_mul, Real.exp_log hρ]
  rw [hExp] at hBound
  obtain ⟨hLog, hMoment⟩ := denseBath_bornDefectCrossRatio_logMoment (G := G) hD₀ hp
    H K y a U v w hv hvw (by norm_num : 0 < (2 : ℝ))
  rw [ENNReal.ofReal_ofNat] at hLog
  exact denseBath_logDecay_of_fractional hD₀ hp H K y a U v w hs₀ hs₁.le hβ₀ hF.le
    hFrac hBound hLog hMoment

/-- Decay of the actual logarithmic cross-ratio, under any fixed true Born
history and for projected as well as traced holes. The decay and prefactor
are uniform in the period, the active mask, and the profile labels. -/
theorem denseBath_bornDefectCrossRatio_log_decay {D p k : ℕ} (hp : 1 < p)
    (hk : 0 < k) (hD : max 64 (11 * k) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
          (H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p),
        (∀ origin : TorusVertex L L, ∃ i j : Fin k,
          (origin.1 + (i.val : ZMod L), origin.2 + (j.val : ZMod L)) ∉ K) →
        ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
          let G := torusGraph L L
          let ν := gaussianGraphBornTilt (G := G) (D := D) H y
          let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
          Integrable (fun z ↦ |Real.log (Q z)|) ν ∧
            (∫ z, |Real.log (Q z)| ∂ν) ≤ C * Real.exp (-β * (G.dist v w : ℝ)) := by
  have h64 : 64 ≤ D := (le_max_left _ _).trans hD
  obtain ⟨hs, hs₁, _⟩ := denseBath_fraction_spec h64
  exact denseBath_profile_log_decay (fun L _ _ _ K ↦ ∀ origin : TorusVertex L L, ∃ i j : Fin k,
    (origin.1 + (i.val : ZMod L), origin.2 + (j.val : ZMod L)) ∉ K)
    (by omega : D ≠ 0) hp (by linarith only [hs]) hs₁ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
    (denseBath_bornDefectCrossRatio_fractional_decay hp hk hD)

end Torus

end PEPSProofs.ReadoutBorn
