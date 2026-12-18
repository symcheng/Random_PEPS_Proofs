import PEPSProofs.BornTiltExterior
import PEPSProofs.BornTiltConnected
import PEPSProofs.BornSupportPercolation
import PEPSProofs.BornLogFromCrossRatio
import Mathlib.Analysis.MeanInequalitiesPow

/-! Sum the actual two-hole terms under the normalized one-history tilt. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The Gaussian law tilted by a fixed Born history. -/
def gaussianGraphBornTilt (H : Finset V) (y : H → Fin p) : Measure (gaussianGraphSamples G D p) :=
  (gaussianGraphLaw G D p).withDensity fun x ↦ ENNReal.ofReal (bornTiltWeight (gaussianGraphRows x) H Finset.univ y)

theorem gaussianGraphBornTilt_isProbabilityMeasure (hD : D ≠ 0) (hp : 1 < p)
    (H : Finset V) (y : H → Fin p) : IsProbabilityMeasure (gaussianGraphBornTilt (G := G) (D := D) H y) := by
  refine ⟨?_⟩
  rw [gaussianGraphBornTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact gaussianGraph_bornTiltWeight_lintegral hD hp H Finset.univ y

/-- The cross-ratio when the physical rows in `K` have been selected. -/
def bornDefectCrossRatio (K : Finset V) (a : K → Fin p) (U : Finset V) (v w : V)
    (z : gaussianGraphSamples G D p) : ℝ :=
  let F := partialContraction (bornDefectRows (gaussianGraphRows z) K a)
  F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U))

theorem measurable_bornDefectCrossRatio (K : Finset V) (a : K → Fin p) (U : Finset V) (v w : V) :
    Measurable (bornDefectCrossRatio (G := G) (D := D) K a U v w) := by
  exact ((measurable_gaussianGraph_bornDefectContraction K _ a).mul
    (measurable_gaussianGraph_bornDefectContraction K _ a)).div
    ((measurable_gaussianGraph_bornDefectContraction K _ a).mul
      (measurable_gaussianGraph_bornDefectContraction K _ a))

/-- The signed contribution of one support to the cross-ratio error. -/
def bornDefectSupportTerm (K : Finset V) (a : K → Fin p) (U S : Finset V) (v w : V)
    (z : gaussianGraphSamples G D p) : ℝ :=
  let A := bornDefectRows (gaussianGraphRows z) K a
  let F := partialContraction A
  ((1 / 2 : ℝ) * (crossRatioTwoHoleActivity A U S v w * F (U ∩ componentExterior G S) ^ 2)) /
    (F (insert v U) * F (insert w U))

private theorem abs_sum_rpow_le {ι : Type*} (A : Finset ι) (b : ι → ℝ) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    |∑ i ∈ A, b i| ^ s ≤ ∑ i ∈ A, |b i| ^ s := by
  classical
  refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hs.le).trans ?_
  induction A using Finset.induction_on with
  | empty => simp [hs.ne']
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Real.rpow_add_le_add_rpow (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hs.le hs₁).trans
      (add_le_add_right ih _)

/-- The connected expansion bounds the fractional cross-ratio moment by
the sum of the individual support moments. -/
theorem bornDefectCrossRatio_fractional_le_supportSum
    (hD : D ≠ 0) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    let M := fun S z ↦ |bornDefectSupportTerm (G := G) (D := D) K a U S v w z| ^ s
    (∀ S ∈ crossRatioSupports G U v w, Integrable (M S) ν) →
    Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
      (∫ z, |Q z - 1| ^ s ∂ν) ≤ ∑ S ∈ crossRatioSupports G U v w, ∫ z, M S z ∂ν := by
  intro ν Q M hM
  let A := crossRatioSupports G U v w
  have hAC : ν ≪ gaussianGraphLaw G D p := withDensity_absolutelyContinuous _ _
  have hsum : Integrable (fun z ↦ ∑ S ∈ A, M S z) ν := integrable_finsetSum A hM
  have hmeas : Measurable Q := measurable_bornDefectCrossRatio K a U v w
  have hpower : Measurable (fun z ↦ |Q z - 1| ^ s) :=
    (Real.continuous_rpow_const hs.le).measurable.comp (continuous_abs.measurable.comp (hmeas.sub_const 1))
  have hpoint : ∀ᵐ z ∂ν, |Q z - 1| ^ s ≤ ∑ S ∈ A, M S z := by
    filter_upwards [hAC.ae_le (gaussianGraph_bornDefect_ae_pos hD (by omega : p ≠ 0) K a)] with z hz
    have hidentity : Q z - 1 = ∑ S ∈ A, bornDefectSupportTerm K a U S v w z := by
      dsimp only [Q, bornDefectCrossRatio]
      rw [partialContraction_crossRatio_sub_one_eq_twoHoleSum _ hD U v w hvw hv hw
        (hz _).ne' (hz _).ne', Finset.mul_sum, Finset.sum_div]
      rfl
    rw [hidentity]
    exact abs_sum_rpow_le A _ hs hs₁
  have hInt := hsum.mono_nonneg hpower.aestronglyMeasurable
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg (Q z - 1)) s) hpoint
  refine ⟨hInt, (integral_mono_ae hInt hsum hpoint).trans ?_⟩
  rw [integral_finsetSum A hM]

/-- The fractional-moment part of `ext:prop:tilted` from the individual
support moments and the percolation sum. -/
theorem bornDefectCrossRatio_fractional_of_supportMoments
    (hD : D ≠ 0) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    {s C x x' θ : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hC : 0 ≤ C)
    (hx : 0 < x) (hxx' : x < x') (hθ : 0 ≤ θ) (hxθ : x' ≤ 1 - θ) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    let M := fun S z ↦ |bornDefectSupportTerm (G := G) (D := D) K a U S v w z| ^ s
    (∀ S ∈ crossRatioSupports G U v w, Integrable (M S) ν ∧
      (∫ z, M S z ∂ν) ≤ C * (x ^ (S.card - 2) * θ ^ (neighborhoodRing G S).card)) →
    Integrable (fun z ↦ |Q z - 1| ^ s) ν ∧
      (∫ z, |Q z - 1| ^ s ∂ν) ≤ C * (x⁻¹ * (x / x') ^ G.dist v w) := by
  intro ν Q M hMom
  let A := crossRatioSupports G U v w
  obtain ⟨hInt, hSum⟩ := bornDefectCrossRatio_fractional_le_supportSum hD hp H K y a U v w hvw hv hw
    hs hs₁ (fun S hS ↦ (hMom S hS).1)
  refine ⟨hInt, hSum.trans ?_⟩
  refine (Finset.sum_le_sum fun S hS ↦ (hMom S hS).2).trans ?_
  rw [← Finset.mul_sum]
  have hA : A ⊆ exteriorRootComponents G (Finset.univ.erase w) v := Finset.filter_subset _ _
  exact mul_le_mul_of_nonneg_left (twoHoleSupport_geometric_sum hvw hA
    (fun S hS ↦ ((mem_crossRatioSupports U v w S).mp hS).2.1) hx hxx' hθ hxθ) hC

/-- From the support moments and the higher logarithmic moment, obtain the
rate in `ext:prop:tilted` under the probability tilt for the previous history. -/
theorem bornDefectCrossRatio_log_of_supportMoments
    (hD : D ≠ 0) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U : Finset V) (v w : V) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U)
    {s t C B x x' θ : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 1 < t) (hC : 0 ≤ C)
    (hx : 0 < x) (hxx' : x < x') (hθ : 0 ≤ θ) (hxθ : x' ≤ 1 - θ) :
    let ν := gaussianGraphBornTilt (G := G) (D := D) H y
    let Q := bornDefectCrossRatio (G := G) (D := D) K a U v w
    let M := fun S z ↦ |bornDefectSupportTerm (G := G) (D := D) K a U S v w z| ^ s
    let A := (2 : ℝ) ^ s * (C * x⁻¹)
    (∀ S ∈ crossRatioSupports G U v w, Integrable (M S) ν ∧
      (∫ z, M S z ∂ν) ≤ C * (x ^ (S.card - 2) * θ ^ (neighborhoodRing G S).card)) →
    MemLp (fun z ↦ |Real.log (Q z)|) (ENNReal.ofReal t) ν →
    (∫ z, |Real.log (Q z)| ^ t ∂ν) ≤ B →
    (∫ z, |Real.log (Q z)| ∂ν) ≤
      (A + B ^ (1 / t) * A ^ (1 - 1 / t)) * ((x / x') ^ (1 - 1 / t)) ^ G.dist v w := by
  intro ν Q M A hMom hLog hB
  let _ : IsProbabilityMeasure ν := gaussianGraphBornTilt_isProbabilityMeasure hD hp H y
  have hr : 0 < x / x' := div_pos hx (hx.trans hxx')
  have hr₁ : x / x' ≤ 1 := (div_le_one (hx.trans hxx')).mpr hxx'.le
  obtain ⟨hInt, hFrac⟩ := bornDefectCrossRatio_fractional_of_supportMoments hD hp H K y a U v w hvw hv hw
    hs hs₁ hC hx hxx' hθ hxθ hMom
  exact integral_abs_log_le_crossRatio_geometric ν Q (measurable_bornDefectCrossRatio K a U v w)
    hs hs₁ ht hr hr₁ (mul_nonneg hC (inv_nonneg.mpr hx.le)) (G.dist v w) hInt hLog
    (hFrac.trans_eq (mul_assoc _ _ _).symm) hB

end PEPSProofs.ReadoutBorn
