import PEPSProofs.CheckerboardMixedSpectatorWickRotation
import PEPSProofs.CheckerboardRayAngleBound

/-! The fixed-covariance signed Wick bound for the actual pair of mixed
spectator Born cavities. -/

open Matrix MeasureTheory QICLean.ComplexGaussian Set
open scoped BigOperators Matrix ComplexOrder ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction)
open FrontierHaar (BoundaryIndex BoundaryDirection BoundarySample boundaryHaar boundaryFactor)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev Fresh (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev Spectator (c : Cut G) (x : V) (D : ℕ) := c.OtherSelectedEdge x → Fin D
private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints
private abbrev ActiveSpectator (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}
private abbrev MixedSample (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v

local instance (c : Cut G) (x : V) : Fintype (Fresh c x D) := Fintype.ofFinite _
local instance (c : Cut G) (x : V) : DecidableEq (Fresh c x D) := Classical.decEq _
local instance (c : Cut G) (x : V) : Fintype (c.OtherSelectedEdge x → Direction D) :=
  Fintype.ofFinite _

/-- The actual child marginal on the fresh input and old selected
spectator legs after the native mixed Born rotation. -/
def checkerboardMixedRotatedChildBornMarginal (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (Q : MixedSample c x H D p)
    (z : gaussianGraphSamples G D p) (U : ActiveSpectator c x) :
    Matrix (Fresh c x D × Spectator c x D) (Fresh c x D × Spectator c x D) ℂ :=
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let e := (c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
  checkerboardChildMarginal c x hx (partialTraceRight ((M.2 U).submatrix e e))

private theorem readRight_sub' {I R : Type*} [Fintype R]
    (A B : Matrix (I × R) (I × R) ℂ) (O : Matrix R R ℂ) :
    readRight (A - B) O = readRight A O - readRight B O := by
  ext i j
  simp only [FrontierParseval.readRight_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem numberedCoefficient_sub {D : ℕ} {I : Type*} (es : List (FrontierHaar.Endpoint D))
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (Q : BoundarySample es) (j : BoundaryDirection es) :
    checkerboardSpectatorCoefficient es (A - B) Q j =
      checkerboardSpectatorCoefficient es A Q j - checkerboardSpectatorCoefficient es B Q j := by
  simp only [checkerboardSpectatorCoefficient_eq_readRight, readRight_sub']

/-- The exact signed difference in actual spectator coordinates. Both
cavities use the same Gaussian and mixed Haar draws. -/
theorem checkerboardMixedRotatedBorn_readRight_difference [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : MixedSample c x H D p) (z : gaussianGraphSamples G D p) (U U' : ActiveSpectator c x)
    (j : c.OtherSelectedEdge x → Direction D) :
    let B := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U.val h hD hp
    let B' := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U'.val h hD hp
    let es := checkerboardMixedHaarList c x H hD hp
    let W := checkerboardBoundarySampleInv es (checkerboardMixedHaarNumbering c x H hD hp Q)
    readRight (checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U -
      checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U') (indexedObservable j) =
      checkerboardSpectatorCoefficient es (B - B') W (checkerboardMixedWickDirection c x hx H hD hp j) := by
  intro B B' es W
  rw [readRight_sub', numberedCoefficient_sub]
  exact congrArg₂ Sub.sub
    (checkerboardMixedRotatedBorn_readRight_eq_coefficient c x hx H h hD hp Q z U j)
    (checkerboardMixedRotatedBorn_readRight_eq_coefficient c x hx H h hD hp Q z U' j)

private theorem mixedBornMarginal_trace_one [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) (U : ActiveSpectator c x)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows A H h) U.val).trace ≠ 0) :
    (checkerboardNumberedMixedBornMarginal c x hx A H U.val h hD hp).trace = 1 := by
  have hState := (checkerboardNumberedMixedBornMarginal_properties c x hx A H U.val h hD hp).2
  exact hState.trans ((c.fullDeletion x).augmentedState_trace (bornDefectRows A H h) U.val _ U.property hU)

set_option maxHeartbeats 1200000 in
/-- At fixed covariance the native signed error and reference readouts
obey the product Haar/Wick bound with the actual spectator error energy.
The two nonzero child traces are the normalization conditions. -/
theorem checkerboardActualMixedBorn_fixedCovariance_bound [NeZero D] {k : ℕ} [NeZero k]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (z : gaussianGraphSamples G D p) (U U' : ActiveSpectator c x)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (cov : Fresh c x D → ℝ) (hc₀ : ∀ i, 0 ≤ cov i) (hc₁ : ∀ i, cov i ≤ 1)
    (S : ℝ) (hS : (k : ℝ) * (∑ i, (1 - cov i)) ≤ S) :
    let ν := checkerboardMixedSpectatorHaarLaw c x H D p
    let B := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U.val h hD hp
    let B' := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U'.val h hD hp
    let Δ := partialTraceRight (B - B')
    let T (Q : MixedSample c x H D p) (V : ActiveSpectator c x) :=
      checkerboardMixedRotatedChildBornMarginal c x hx H h Q z V
    let E (Q : MixedSample c x H D p) (j : c.OtherSelectedEdge x → Direction D) :=
      readRight (T Q U - T Q U') (indexedObservable j)
    let R (Q : MixedSample c x H D p) (j : c.OtherSelectedEdge x → Direction D) :=
      readRight (T Q U') (indexedObservable j)
    let M (Q : MixedSample c x H D p) := ∑ j, ∫ g,
      (deletionRowOutput (checkerboardWhitenedInput cov Δ) g).trace *
        (Matrix.tracelessPart (deletionRowOutput (checkerboardWhitenedInput cov (E Q j)) g) *
          Matrix.tracelessPart (deletionRowOutput (checkerboardWhitenedInput cov (R Q j)) g)).trace
            ∂law (Fin k × Fresh c x D)
    Integrable (fun Q ↦ ∑ j, frobeniusNormSq (E Q j)) ν ∧ Integrable M ν ∧
      ‖∫ Q, M Q ∂ν‖ ≤ (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (∫ Q, ∑ j, frobeniusNormSq (E Q j) ∂ν) *
            (Real.sqrt (boundaryFactor (checkerboardMixedHaarList c x H hD hp)) *
              (checkerboardWhitenedInput cov (partialTraceRight B')).trace.re))) := by
  classical
  intro ν B B' Δ T E R M
  let es := checkerboardMixedHaarList c x H hD hp
  let ρ := boundaryHaar es
  let num : MixedSample c x H D p → BoundarySample es :=
    checkerboardBoundarySampleInv es ∘ checkerboardMixedHaarNumbering c x H hD hp
  let direction := checkerboardMixedWickDirection c x hx H hD hp
  have hB := (checkerboardNumberedMixedBornMarginal_properties c x hx (gaussianGraphRows z) H U.val h hD hp).1
  have hB' := (checkerboardNumberedMixedBornMarginal_properties c x hx (gaussianGraphRows z) H U'.val h hD hp).1
  have hΔ : Δ.IsHermitian := Matrix.partialTraceRight_isHermitian (hB.isHermitian.sub hB'.isHermitian)
  have htrace : Δ.trace = 0 := by
    dsimp only [Δ]
    rw [trace_partialTraceRight, Matrix.trace_sub,
      mixedBornMarginal_trace_one c x hx (gaussianGraphRows z) H h hD hp U hU,
      mixedBornMarginal_trace_one c x hx (gaussianGraphRows z) H h hD hp U' hU', sub_self]
  have hE (Q : MixedSample c x H D p) (j : c.OtherSelectedEdge x → Direction D) :
      E Q j = checkerboardSpectatorCoefficient es (B - B') (num Q) (direction j) :=
    checkerboardMixedRotatedBorn_readRight_difference c x hx H h hD hp Q z U U' j
  have hR (Q : MixedSample c x H D p) (j : c.OtherSelectedEdge x → Direction D) :
      R Q j = checkerboardSpectatorCoefficient es B' (num Q) (direction j) :=
    checkerboardMixedRotatedBorn_readRight_eq_coefficient c x hx H h hD hp Q z U' j
  let energy (W : BoundarySample es) := ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es (B - B') W a)
  have hLaw : MeasurePreserving num ν ρ :=
    checkerboardMixedHaarAdjointNumbering_measurePreserving c x H hD hp
  have hIEnergy : Integrable energy ρ := checkerboardSpectator_energy_integrable es (B - B')
  have hMeasEnergy : AEStronglyMeasurable energy (Measure.map num ν) :=
    hLaw.map_eq.symm ▸ hIEnergy.aestronglyMeasurable
  have hEnergyEq : (fun Q ↦ ∑ j, frobeniusNormSq (E Q j)) = energy ∘ num := by
    funext Q
    simp_rw [hE Q]
    exact direction.sum_comp fun a ↦ frobeniusNormSq (checkerboardSpectatorCoefficient es (B - B') (num Q) a)
  have hEnergyInt := integral_map hLaw.aemeasurable hMeasEnergy
  rw [hLaw.map_eq] at hEnergyInt
  change (∫ W, energy W ∂ρ) = ∫ Q, (energy ∘ num) Q ∂ν at hEnergyInt
  rw [← hEnergyEq] at hEnergyInt
  let summand (W : BoundarySample es) (a : BoundaryDirection es) : ℂ := ∫ g,
    (deletionRowOutput (checkerboardWhitenedInput cov Δ) g).trace *
      (Matrix.tracelessPart (deletionRowOutput
          (checkerboardWhitenedInput cov (checkerboardSpectatorCoefficient es (B - B') W a)) g) *
        Matrix.tracelessPart (deletionRowOutput
          (checkerboardWhitenedInput cov (checkerboardSpectatorCoefficient es B' W a)) g)).trace
      ∂law (Fin k × Fresh c x D)
  let m (W : BoundarySample es) := ∑ a, summand W a
  have hM : M = m ∘ num := by
    funext Q
    dsimp only [M, m, Function.comp_apply]
    simp_rw [hE Q, hR Q]
    exact direction.sum_comp (summand (num Q))
  obtain ⟨hInt, hBound⟩ := checkerboardNumberedMixedBorn_Wick_bound (k := k) c x hx (gaussianGraphRows z)
    H U'.val h hD hp cov Δ hΔ htrace (B - B') hc₀ hc₁ S hS
  change Integrable (m ∘ num) ν at hInt
  refine ⟨hEnergyEq.symm ▸ hLaw.integrable_comp_of_integrable hIEnergy, hM.symm ▸ hInt, ?_⟩
  rw [hM, ← hEnergyInt]
  exact hBound

/-- The three-denominator Laplace kernel for a real signed numerator. -/
def checkerboardSignedLaplaceKernel {Ω : Type*} (n z z₀ z' : Ω → ℝ)
    (v : (ℝ × ℝ × ℝ) × Ω) : ℝ :=
  n v.2 * Real.exp (-(v.1.1 * z v.2 + v.1.2.1 * z₀ v.2 + v.1.2.2 * z' v.2))

set_option maxHeartbeats 600000 in
/-- Integrability of the original normalized signed term provides the
Fubini input for the three-denominator Laplace kernel. -/
theorem checkerboard_signed_laplace_kernel_eq_inverse
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {n z z₀ z' : Ω → ℝ} (hmn : Measurable n)
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hInt : Integrable (fun ω ↦ n ω / (z ω * z₀ ω * z' ω)) μ) :
    let F := checkerboardSignedLaplaceKernel n z z₀ z'
    Integrable F (checkerboardLaplaceTripleMeasure.prod μ) ∧
      (∫ v, F v ∂checkerboardLaplaceTripleMeasure.prod μ) =
        ∫ ω, n ω / (z ω * z₀ ω * z' ω) ∂μ := by
  intro F
  let ν := checkerboardLaplaceTripleMeasure
  have hF : Measurable F := by
    change Measurable (fun v : (ℝ × ℝ × ℝ) × Ω ↦ n v.2 *
      Real.exp (-(v.1.1 * z v.2 + v.1.2.1 * z₀ v.2 + v.1.2.2 * z' v.2)))
    fun_prop
  let r (ω : Ω) := n ω / z' ω
  let P (ω : Ω) (q : ℝ × ℝ × ℝ) :=
    z' ω * Real.exp (-(q.1 * z ω + q.2.1 * z₀ ω + q.2.2 * z' ω))
  have hP (ω : Ω) : Measurable (P ω) := by dsimp only [P]; fun_prop
  have eqMul (ω : Ω) (hω : 0 < z' ω) (q : ℝ × ℝ × ℝ) : F (q, ω) = r ω * P ω q := by
    dsimp only [F, checkerboardSignedLaplaceKernel, r, P]
    field_simp [hω.ne']
  have eqInv (ω : Ω) : r ω * (z ω * z₀ ω)⁻¹ = n ω / (z ω * z₀ ω * z' ω) := by
    simp only [r, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]
  have hAbs :
      (∫⁻ v, ENNReal.ofReal ‖F v‖ ∂ν.prod μ) =
        ∫⁻ ω, ENNReal.ofReal ‖n ω / (z ω * z₀ ω * z' ω)‖ ∂μ := by
    have hMeas : Measurable (fun v ↦ ENNReal.ofReal ‖F v‖) := by fun_prop
    rw [lintegral_prod_symm _ hMeas.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hPos] with ω hω
    have hEq (q : ℝ × ℝ × ℝ) : ‖F (q, ω)‖ = |r ω| * P ω q := by
      have hPQ : 0 ≤ P ω q := mul_nonneg hω.2.2.le (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, eqMul ω hω.2.2, abs_mul, abs_of_nonneg hPQ]
    simp_rw [hEq, ENNReal.ofReal_mul (abs_nonneg (r ω))]
    rw [lintegral_const_mul _ (hP ω).ennreal_ofReal,
      checkerboard_three_laplace_mass hω.1 hω.2.1 hω.2.2, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hω.1.le hω.2.1.le)), ← abs_mul, eqInv, Real.norm_eq_abs]
  have hFI : Integrable F (ν.prod μ) :=
    ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_norm F).2
      (hAbs.symm ▸ (hasFiniteIntegral_iff_norm _).1 hInt.hasFiniteIntegral)⟩
  refine ⟨hFI, ?_⟩
  rw [integral_prod_symm _ hFI]
  refine integral_congr_ae ?_
  filter_upwards [hPos] with ω hω
  simp_rw [eqMul ω hω.2.2]
  have hPInt : (∫ q, P ω q ∂ν) = (z ω * z₀ ω)⁻¹ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun q ↦ mul_nonneg hω.2.2.le (Real.exp_nonneg _))
      (hP ω).aestronglyMeasurable]
    rw [checkerboard_three_laplace_mass hω.1 hω.2.1 hω.2.2,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hω.1.le hω.2.1.le))]
  rw [integral_const_mul, hPInt, eqInv]

set_option maxHeartbeats 650000 in
/-- Assemble angular bounds after the signed Gaussian and Haar average
at each tilt. The fiber average is taken before the absolute value, as
required to retain the signed Wick cancellation. -/
theorem checkerboard_signed_averaged_laplace_le_mixed_inverse
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : (ℝ × ℝ × ℝ) × Ω → ℝ} (hF : Measurable F)
    (hInt : Integrable F (checkerboardLaplaceTripleMeasure.prod μ))
    {z z₀ z' : Ω → ℝ} (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hMass : (∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂μ) ≠ ∞)
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (1 - s) *
        |∫ ω, F ((t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)), ω) ∂μ|)) ≤
        ENNReal.ofReal K *
          checkerboardLaplaceRayLIntegral μ (checkerboardLaplaceReferenceKernel z z₀ z') s u) :
    |∫ v, F v ∂checkerboardLaplaceTripleMeasure.prod μ| ≤
      K * ∫ ω, (z ω * z₀ ω)⁻¹ ∂μ := by
  let avg (q : ℝ × ℝ × ℝ) := ∫ ω, F (q, ω) ∂μ
  let G (v : (ℝ × ℝ × ℝ) × Ω) := avg v.1
  have hAvg : Measurable avg := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := hAvg.comp measurable_fst
  have hRay (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
      checkerboardLaplaceRayLIntegral μ (fun v ↦ ENNReal.ofReal |G v|) s u =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (1 - s) *
          |∫ ω, F ((t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)), ω) ∂μ|) := by
    unfold checkerboardLaplaceRayLIntegral
    refine lintegral_congr fun t ↦ ?_
    simp only [G, avg, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_mul (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs.2.le))]
  obtain ⟨hIntG, hGbound⟩ := checkerboard_signed_laplace_integral_le_mixed_inverse μ hG
    hmz hmz₀ hmz' hPos hMass (K := ENNReal.ofReal K) ENNReal.ofReal_ne_top
    (fun s hs u hu ↦ (hRay s hs u).trans_le (hBound s hs u hu))
  have hEqual :
      (∫ v, F v ∂checkerboardLaplaceTripleMeasure.prod μ) =
        ∫ v, G v ∂checkerboardLaplaceTripleMeasure.prod μ := by
    rw [integral_prod _ hInt, integral_prod _ hIntG]
    simp [G, avg, measureReal_def]
  rw [hEqual]
  simpa only [ENNReal.toReal_ofReal hK] using hGbound

end PEPSProofs.ReadoutBorn
