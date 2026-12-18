import PEPSProofs.BornTiltSupportPercolation
import PEPSProofs.BornTiltGraphLog

/-! Cross-ratio decay from the manuscript's Born-tilted percolation
condition, on the original Gaussian law of a fixed sharp history. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

def bornTiltInflatedInteriorWeight (D p r : ℕ) (s : ℝ) : ℝ :=
  bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) * bornTiltInteriorWeight D p s

def bornTiltInflatedRingWeight (D p r : ℕ) (s : ℝ) : ℝ :=
  bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) * bornTiltRingWeight D p s

def bornTiltInflatedPrefactor (D p r : ℕ) (s : ℝ) : ℝ :=
  bornTiltSupportPrefactor D p s * bornTiltMeasuredMultiplier D p s ^ (1 + 4 / (r : ℝ))

def bornTiltCrossRatioRate (D p r : ℕ) (s t x' : ℝ) : ℝ :=
  (bornTiltInflatedInteriorWeight D p r s / x') ^ (1 - 1 / t)

def bornTiltCrossRatioLogConstant (D p r : ℕ) (s t : ℝ) : ℝ :=
  let A := (2 : ℝ) ^ s * (bornTiltInflatedPrefactor D p r s *
    (bornTiltInflatedInteriorWeight D p r s)⁻¹)
  A + (bornCrossRatioLogBound p t).toReal ^ (1 / t) * A ^ (1 - 1 / t) + 1

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Proposition `ext:prop:tilted`, for the normalized Born tilt of any
fixed sharp history. The upper endpoint of the interval for `x'` is
allowed, because all Gamma infima are used without slack. -/
theorem bornDefectCrossRatio_log_le_geometric_rate
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    (hHK : H ⊆ K) (hKU : K ⊆ U) {s t x' : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤) (hc' : bornTiltSkippedCost D p s < ⊤)
    (hc₁ : bornTiltSharpCost D p s < ⊤)
    {r : ℕ} (hr : 0 < r) (hSep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → r ≤ G.dist i j)
    (hxx' : bornTiltInflatedInteriorWeight D p r s < x')
    (hxθ : x' ≤ 1 - bornTiltInflatedRingWeight D p r s) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    Integrable (fun z ↦ |Real.log (Q z)|) ν ∧
      (∫ z, |Real.log (Q z)| ∂ν) ≤ bornTiltCrossRatioLogConstant D p r s t *
        bornTiltCrossRatioRate D p r s t x' ^ G.dist v w := by
  classical
  intro ν Q
  let x := bornTiltInflatedInteriorWeight D p r s
  let θ := bornTiltInflatedRingWeight D p r s
  let C := bornTiltInflatedPrefactor D p r s
  have hp₀ := zero_lt_one.trans hp
  have hγ := zero_lt_one.trans_le (bornTiltMeasuredMultiplier_ge_one D p s)
  have hx : 0 < x := mul_pos (Real.rpow_pos_of_pos hγ _) (bornTiltInteriorWeight_pos hD hp₀ hs hs₁ hc)
  have hθ : 0 < θ := mul_pos (Real.rpow_pos_of_pos hγ _) (bornTiltRingWeight_pos hD hp₀ hs hs₁ hc)
  have hC : 0 ≤ C := by unfold C bornTiltInflatedPrefactor bornTiltSupportPrefactor; positivity
  have hMom (S : Finset V) (hS : S ∈ crossRatioSupports G U v w) :
      Integrable (fun z ↦ |bornDefectSupportTerm K a U S v w z| ^ s) ν ∧
      (∫ z, |bornDefectSupportTerm K a U S v w z| ^ s ∂ν) ≤
        C * (x ^ (S.card - 2) * θ ^ (neighborhoodRing G S).card) :=
    bornDefectSupportTerm_integral_le_percolation hD hp H K y a U S v w hvw hv hw hHK hKU hS
      (bornSupportConnected_of_crossRatioSupports hS) hs hs₁ hc hc' hc₁ hr hSep
  have hvK : v ∉ K := fun h ↦ hv (hKU h)
  have hvH : v ∉ H := fun h ↦ hvK (hHK h)
  have hLog := bornDefectCrossRatio_bornTilt_logMoment (G := G) (D := D) hD.ne' hp H K y a U v w hv hvw hvH hvK
    (zero_lt_one.trans ht)
  let _ : IsProbabilityMeasure ν := gaussianGraphBornTilt_isProbabilityMeasure hD.ne' hp H y
  refine ⟨hLog.1.integrable (ENNReal.one_le_ofReal.mpr ht.le), ?_⟩
  have hBound := bornDefectCrossRatio_log_of_supportMoments (G := G) (D := D) hD.ne' hp H K y a U v w hvw hv hw
    hs hs₁.le ht hC hx hxx' hθ.le hxθ hMom hLog.1 hLog.2
  have hRate : 0 ≤ bornTiltCrossRatioRate D p r s t x' :=
    Real.rpow_nonneg (div_nonneg hx.le (hx.trans hxx').le) _
  exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg hRate _))

end PEPSProofs.ReadoutBorn
