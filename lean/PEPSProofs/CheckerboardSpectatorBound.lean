import PEPSProofs.CheckerboardSignedOperator
import PEPSProofs.FrontierBoundaryBasis
import Mathlib.MeasureTheory.Function.L2Space

/-! Fixed-covariance bounds for the signed cubic with independent spectator
endpoint rotations. -/

open MeasureTheory Matrix QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For a positive matrix its Hilbert–Schmidt norm is at most its trace. -/
theorem checkerboard_sqrt_frobeniusNormSq_le_trace (B : Matrix I I ℂ) (hB : B.PosSemidef) :
    Real.sqrt (frobeniusNormSq B) ≤ B.trace.re := by
  refine Real.sqrt_le_iff.mpr ⟨(Complex.nonneg_iff.mp hB.trace_nonneg).1, ?_⟩
  have htrace : B.trace.re = ∑ i, hB.isHermitian.eigenvalues i := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [frobeniusNormSq, ← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    hB.isHermitian.eq, ← pow_two, hB.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum, htrace]
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ ↦ hB.eigenvalues_nonneg i))

/-- Whitening preserves positivity, including a singular covariance. -/
theorem checkerboardWhitenedInput_posSemidef (c : I → ℝ) (B : Matrix I I ℂ) (hB : B.PosSemidef) :
    (checkerboardWhitenedInput c B).PosSemidef := by
  let C := diagonal (fun i ↦ (Real.sqrt (c i) : ℂ))
  have hC : Cᴴ = C := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, Matrix.conjTranspose_apply]
    · simp [C, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  change (C * B * C).PosSemidef
  simpa only [hC] using hB.conjTranspose_mul_mul_same C

/-- With no spectator legs, the reference coefficient is one positive
matrix and its whitened trace pays for its Hilbert–Schmidt norm. -/
theorem checkerboardSignedWick_ray_noSpectator_bound {k : ℕ} [NeZero k]
    (c : I → ℝ) (Δ A B : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (hB : B.PosSemidef) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - c i)) ≤ S) :
    let A₀ := checkerboardWhitenedInput c Δ
    let A' := checkerboardWhitenedInput c A
    let B' := checkerboardWhitenedInput c B
    ‖∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput A' g) *
        Matrix.tracelessPart (deletionRowOutput B' g)).trace ∂law (Fin k × I)‖ ≤
      (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (frobeniusNormSq A) * B'.trace.re)) := by
  intro A₀ A' B'
  have h := checkerboardSignedWick_ray_sum_bound (k := k) c Δ hΔ htrace hc₀ hc₁
    (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) S hS
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  refine h.trans ?_
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hFactor : 0 ≤ 1 - ((k : ℝ) ^ 2)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hk))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (checkerboard_sqrt_frobeniusNormSq_le_trace B'
      (checkerboardWhitenedInput_posSemidef c B hB)) (Real.sqrt_nonneg _)) (by positivity)) hFactor

/-- The no-spectator bound with the selected covariance spectrum, the full
logarithmic derivative and the exact whitened trace of the reference. -/
theorem checkerboardSignedWick_gaussian_ray_noSpectator_bound {J : Type*} [Fintype J]
    {k : ℕ} [NeZero k] (eigenvalue : J → ℝ) (μ : I → ℝ)
    (heigenvalue : ∀ j, 0 ≤ eigenvalue j) (hμ : ∀ i, 0 ≤ μ i)
    (rows : Fin k × I ↪ J) (hRows : ∀ q, eigenvalue (rows q) = μ q.2)
    {t : ℝ} (ht : 0 ≤ t) (Δ A B : Matrix I I ℂ)
    (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0) (hB : B.PosSemidef) :
    let c := checkerboardRayCovariance μ t
    let Z := checkerboardGaussianRayNormalizer eigenvalue
    let S := -t * deriv Z t / Z t
    let A₀ := checkerboardWhitenedInput c Δ
    let A' := checkerboardWhitenedInput c A
    let B' := checkerboardWhitenedInput c B
    ‖∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput A' g) *
        Matrix.tracelessPart (deletionRowOutput B' g)).trace ∂law (Fin k × I)‖ ≤
      (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (frobeniusNormSq A) * checkerboardRayWhitenedTrace μ (fun i ↦ (B i i).re) t)) := by
  intro c Z S A₀ A' B'
  have hc₀ (i : I) : 0 ≤ c i :=
    inv_nonneg.mpr (zero_le_one.trans (le_add_of_nonneg_right (mul_nonneg ht (hμ i))))
  have hc₁ (i : I) : c i ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (hμ i)))
  have hS : (k : ℝ) * ∑ i, (1 - c i) ≤ S :=
    checkerboardRay_logDeriv_ge_selected_deficits eigenvalue μ heigenvalue rows hRows ht
  rw [checkerboardRayWhitenedTrace_eq_sqrt_trace μ hμ B ht]
  exact checkerboardSignedWick_ray_noSpectator_bound c Δ A B hΔ htrace hB hc₀ hc₁ S hS

section Spectator

open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection BoundaryMatrix
  boundaryRotatedObservable boundaryHaar boundaryEnergy boundaryFactor)

variable {D : ℕ} (es : List (Endpoint D))

private def checkerboardSpectatorBlock (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (i j : I) : BoundaryMatrix es := fun x y ↦ B (i, x) (j, y)

/-- One matrix coefficient on the retained input, after reading out the
tensor product of the lifted traceless spectator probes. -/
def checkerboardSpectatorCoefficient (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) (a : BoundaryDirection es) : Matrix I I ℂ :=
  fun i j ↦ (checkerboardSpectatorBlock es B i j * boundaryRotatedObservable es U a).trace

omit [DecidableEq I] in
private theorem checkerboardSpectator_energy_eq_boundaryEnergy
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (U : BoundarySample es) :
    (∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a)) =
      ∑ i, ∑ j, boundaryEnergy es (checkerboardSpectatorBlock es B i j) U := by
  simp only [frobeniusNormSq, Matrix.frobenius_norm_sq_eq_sum, checkerboardSpectatorCoefficient,
    FrontierHaar.boundaryEnergy_eq_sum_trace]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

omit [DecidableEq I] in
/-- The reference coefficient energy is integrable over all independent
spectator Haar rotations. -/
theorem checkerboardSpectator_energy_integrable
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) :
    Integrable (fun U ↦ ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a)) (boundaryHaar es) := by
  simp_rw [checkerboardSpectator_energy_eq_boundaryEnergy]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    FrontierHaar.integrable_boundaryEnergy es (checkerboardSpectatorBlock es B i j)

omit [DecidableEq I] in
/-- The lifted product probes pay a product of endpoint factors while any
unmeasured input register is left as a matrix coefficient. -/
theorem checkerboardSpectator_energy_integral_le
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) :
    (∫ U, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a) ∂boundaryHaar es) ≤
      boundaryFactor es * frobeniusNormSq B := by
  have hNorm : (∑ i, ∑ j, ‖checkerboardSpectatorBlock es B i j‖ ^ 2) = frobeniusNormSq B := by
    simp only [frobeniusNormSq, Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_prod_type,
      checkerboardSpectatorBlock]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [checkerboardSpectator_energy_eq_boundaryEnergy]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    FrontierHaar.integrable_boundaryEnergy es (checkerboardSpectatorBlock es B i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦
    FrontierHaar.integrable_boundaryEnergy es (checkerboardSpectatorBlock es B _ j))]
  rw [← hNorm]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    FrontierHaar.integral_boundaryEnergy_le es (checkerboardSpectatorBlock es B i j)

/-- Spectator averaging bounds the squared coefficient norm by the
spectator factor times the squared trace of a positive joint input. -/
theorem checkerboardSpectator_energy_integral_le_trace
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (hB : B.PosSemidef) :
    (∫ U, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a) ∂boundaryHaar es) ≤
      boundaryFactor es * B.trace.re ^ 2 :=
  (checkerboardSpectator_energy_integral_le es B).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mp (checkerboard_sqrt_frobeniusNormSq_le_trace B hB)).2
    (FrontierHaar.boundaryFactor_nonneg es))

/-- Whitening the retained legs commutes with taking any spectator
coefficient, since the two readouts act on separate tensor factors. -/
theorem checkerboardSpectatorCoefficient_whitenedInput
    (c : I → ℝ) (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) (a : BoundaryDirection es) :
    checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es B U a) =
      checkerboardSpectatorCoefficient es (checkerboardWhitenedInput (fun q ↦ c q.1) B) U a := by
  apply Matrix.ext
  intro i j
  have hB (x y : BoundaryIndex es) :
      checkerboardSpectatorBlock es (checkerboardWhitenedInput (fun q ↦ c q.1) B) i j x y =
        ((Real.sqrt (c i) : ℂ) * B (i, x) (j, y)) * (Real.sqrt (c j) : ℂ) := by
    change checkerboardWhitenedInput (fun q ↦ c q.1) B (i, x) (j, y) = _
    rw [checkerboardWhitenedInput, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [checkerboardWhitenedInput, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [checkerboardSpectatorCoefficient, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    hB, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  unfold checkerboardSpectatorBlock
  ring

/-- Tracing the whitened joint state gives the trace of the whitened
retained marginal used in the positive Laplace reference. -/
theorem checkerboardWhitenedInput_trace_eq_partialTraceRight {J : Type*} [Fintype J] [DecidableEq J]
    (c : I → ℝ) (B : Matrix (I × J) (I × J) ℂ) :
    (checkerboardWhitenedInput (fun q ↦ c q.1) B).trace =
      (checkerboardWhitenedInput c (partialTraceRight B)).trace := by
  simp only [checkerboardWhitenedInput, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.partialTraceRight_apply, Finset.mul_sum, Finset.sum_mul]

private theorem checkerboard_continuous_boundaryRotatedObservable (a : BoundaryDirection es) :
    Continuous (fun U : BoundarySample es ↦ boundaryRotatedObservable es U a) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
    change Continuous (fun U : unitaryGroup (Fin e.Dim) ℂ × BoundarySample es ↦
      e.rotated a.1 U.1 ⊗ₖ boundaryRotatedObservable es U.2 a.2)
    have he : Continuous (e.rotated a.1) := by
      unfold Endpoint.rotated
      exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
    have hFirst : Continuous (fun U : unitaryGroup (Fin e.Dim) ℂ × BoundarySample es ↦ e.rotated a.1 U.1) :=
      he.comp continuous_fst
    have hRest : Continuous (fun U : unitaryGroup (Fin e.Dim) ℂ × BoundarySample es ↦
      boundaryRotatedObservable es U.2 a.2) := (ih a.2).comp continuous_snd
    apply continuous_pi_iff.mpr
    intro x
    apply continuous_pi_iff.mpr
    intro y
    simp only [Matrix.kroneckerMap_apply]
    exact ((continuous_apply y.1).comp ((continuous_apply x.1).comp hFirst)).mul
      ((continuous_apply y.2).comp ((continuous_apply x.2).comp hRest))

omit [Fintype I] [DecidableEq I] in
private theorem checkerboardSpectatorCoefficient_continuous
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (a : BoundaryDirection es) :
    Continuous (fun U : BoundarySample es ↦ checkerboardSpectatorCoefficient es B U a) := by
  have hObs := checkerboard_continuous_boundaryRotatedObservable es a
  apply continuous_pi_iff.mpr
  intro i
  apply continuous_pi_iff.mpr
  intro j
  simp only [checkerboardSpectatorCoefficient, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  exact continuous_const.mul ((continuous_apply x).comp ((continuous_apply y).comp hObs))

omit [DecidableEq I] in
private theorem checkerboardSpectator_sqrt_energy_memLp
    (B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) :
    MemLp (fun U ↦ Real.sqrt (∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a)))
      2 (boundaryHaar es) := by
  have hI := checkerboardSpectator_energy_integrable es B
  have hmeas := Real.continuous_sqrt.comp_aestronglyMeasurable hI.aestronglyMeasurable
  have hSq : (fun U ↦ (Real.sqrt (∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a))) ^ 2) =
      fun U ↦ ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es B U a) := by
    funext U
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (memLp_two_iff_integrable_sq hmeas).2 (hSq.symm ▸ hI)

set_option maxHeartbeats 850000 in
/-- At fixed covariance, the normalized signed Wick term averaged over the
spectator Haar rotations retains the actual projected error energy and pays
only the square root of the product of spectator factors on the positive input. -/
theorem checkerboardSignedWick_ray_spectator_bound {k : ℕ} [NeZero k]
    (c : I → ℝ) (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (hB : B.PosSemidef)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - c i)) ≤ S) :
    let A₀ := checkerboardWhitenedInput c Δ
    let A' (U : BoundarySample es) (a : BoundaryDirection es) :=
      checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es A U a)
    let B' (U : BoundarySample es) (a : BoundaryDirection es) :=
      checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es B U a)
    let M (U : BoundarySample es) := ∑ a, ∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput (A' U a) g) *
        Matrix.tracelessPart (deletionRowOutput (B' U a) g)).trace ∂law (Fin k × I)
    Integrable M (boundaryHaar es) ∧
      ‖∫ U, M U ∂boundaryHaar es‖ ≤ (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (∫ U, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es A U a)
            ∂boundaryHaar es) * (Real.sqrt (boundaryFactor es) *
              (checkerboardWhitenedInput c (partialTraceRight B)).trace.re))) := by
  intro A₀ A' B' M
  let ν := boundaryHaar es
  let Bwhite := checkerboardWhitenedInput (fun q : I × BoundaryIndex es ↦ c q.1) B
  let EA (U : BoundarySample es) := ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es A U a)
  let EB (U : BoundarySample es) := ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es Bwhite U a)
  let X (U : BoundarySample es) := Real.sqrt (EA U)
  let Y (U : BoundarySample es) := Real.sqrt (EB U)
  let f := 1 - ((k : ℝ) ^ 2)⁻¹
  let R := Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hf : 0 ≤ f := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hk))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hX : MemLp X 2 ν := checkerboardSpectator_sqrt_energy_memLp es A
  have hY : MemLp Y 2 ν := checkerboardSpectator_sqrt_energy_memLp es Bwhite
  have hXY : Integrable (fun U ↦ X U * Y U) ν := hX.integrable_mul hY
  have hNorm (U : BoundarySample es) : ‖M U‖ ≤ (f * R) * (X U * Y U) := by
    have h := checkerboardSignedWick_ray_sum_bound (k := k) c Δ hΔ htrace hc₀ hc₁
      (checkerboardSpectatorCoefficient es A U) (checkerboardSpectatorCoefficient es B U) S hS
    simp only [checkerboardSpectatorCoefficient_whitenedInput] at h
    simpa only [M, X, Y, EA, EB, A', B', A₀, Bwhite, R, f, mul_assoc,
      checkerboardSpectatorCoefficient_whitenedInput] using h
  have hM : Continuous M := by
    dsimp only [M]
    simp_rw [checkerboard_signedWick]
    apply continuous_finsetSum
    intro a _
    have hA : Continuous (A' · a) := by
      change Continuous (fun U ↦ checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es A U a))
      unfold checkerboardWhitenedInput
      exact (continuous_const.mul (checkerboardSpectatorCoefficient_continuous es A a)).mul continuous_const
    have hB' : Continuous (B' · a) := by
      change Continuous (fun U ↦ checkerboardWhitenedInput c (checkerboardSpectatorCoefficient es B U a))
      unfold checkerboardWhitenedInput
      exact (continuous_const.mul (checkerboardSpectatorCoefficient_continuous es B a)).mul continuous_const
    have hTraceConst : Continuous (fun _ : BoundarySample es ↦ A₀.trace) := continuous_const
    have hLeft : Continuous (fun U ↦ A₀.trace • B' U a) := hTraceConst.smul hB'
    have hTwo : Continuous (fun U ↦ A₀ * B' U a + B' U a * A₀) :=
      (continuous_const.matrix_mul hB').add (hB'.matrix_mul continuous_const)
    have hKinv : Continuous (fun _ : BoundarySample es ↦ (k : ℂ)⁻¹) := continuous_const
    have hRight : Continuous (fun U ↦ ((k : ℂ)⁻¹) • (A₀ * B' U a + B' U a * A₀)) := hKinv.smul hTwo
    have hFactor : Continuous (fun _ : BoundarySample es ↦ 1 - ((k : ℂ) ^ 2)⁻¹) := continuous_const
    exact hFactor.mul (hA.matrix_mul (hLeft.add hRight)).matrix_trace
  have hInt : Integrable M ν := (hXY.const_mul (f * R)).mono' hM.measurable.aestronglyMeasurable (ae_of_all _ hNorm)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := X) (g := Y) Real.HolderConjugate.two_two
    (ae_of_all _ (fun U ↦ Real.sqrt_nonneg (EA U))) (ae_of_all _ (fun U ↦ Real.sqrt_nonneg (EB U)))
    (by simpa only [ENNReal.ofReal_ofNat] using hX) (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have hXS (U : BoundarySample es) : X U ^ 2 = EA U :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hYS (U : BoundarySample es) : Y U ^ 2 = EB U :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hCS' : (∫ U, X U * Y U ∂ν) ≤ Real.sqrt (∫ U, EA U ∂ν) * Real.sqrt (∫ U, EB U ∂ν) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hXS, hYS] using hCS
  have hBwhite : Bwhite.PosSemidef := checkerboardWhitenedInput_posSemidef _ B hB
  have hTrace : Real.sqrt (∫ U, EB U ∂ν) ≤
      Real.sqrt (boundaryFactor es) * (checkerboardWhitenedInput c (partialTraceRight B)).trace.re := by
    refine (Real.sqrt_le_sqrt (checkerboardSpectator_energy_integral_le_trace es Bwhite hBwhite)).trans_eq ?_
    rw [Real.sqrt_mul (FrontierHaar.boundaryFactor_nonneg es),
      Real.sqrt_sq (Complex.nonneg_iff.mp hBwhite.trace_nonneg).1,
      checkerboardWhitenedInput_trace_eq_partialTraceRight]
  refine ⟨hInt, (norm_integral_le_integral_norm _).trans ?_⟩
  calc
    _ ≤ ∫ U, (f * R) * (X U * Y U) ∂ν :=
      integral_mono_ae hInt.norm (hXY.const_mul (f * R)) (ae_of_all _ hNorm)
    _ = (f * R) * ∫ U, X U * Y U ∂ν := integral_const_mul _ _
    _ ≤ (f * R) * (Real.sqrt (∫ U, EA U ∂ν) * Real.sqrt (∫ U, EB U ∂ν)) :=
      mul_le_mul_of_nonneg_left hCS' (mul_nonneg hf hR)
    _ ≤ _ := by
      rw [mul_assoc f R]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hTrace (Real.sqrt_nonneg _)) hR) hf

end Spectator

end PEPSProofs.ReadoutBorn
