import QICLean.Probability.ComplexGaussian.RatioTail
import QICLean.Probability.HaarProjection
import PEPSProofs.GaugeGroupingGaussianCoords
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Pi

/-! Monomial moments of the circular coordinates occurring in the replica expansion. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection Filter Set
open PEPSProofs.GaugeGrouping (pairComplex pairSample pairSample_coordinate pairSample_measurePreserving
  rectanglePairLaw)
open scoped BigOperators ComplexConjugate Topology

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem iteratedDeriv_inv_one_sub (n : ℕ) {x : ℝ} (hx : x < 1) :
    iteratedDeriv n (fun t : ℝ ↦ (1 - t)⁻¹) x = (n.factorial : ℝ) * (1 - x)⁻¹ ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun t : ℝ ↦ (1 - t)⁻¹) =ᶠ[𝓝 x]
        fun t ↦ (n.factorial : ℝ) * (1 - t)⁻¹ ^ (n + 1) :=
      Filter.Eventually.mono (Iio_mem_nhds hx) fun _ hy ↦ ih hy
    rw [he.deriv_eq]
    have hi : HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) ((1 - x)⁻¹ ^ 2) x := by
      have hb : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        change HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x at h
        simpa only [zero_sub] using h
      have h := hb.inv (sub_pos.mpr hx).ne'
      change HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) (-(-1 : ℝ) / (1 - x) ^ 2) x at h
      simpa only [Pi.inv_apply, neg_neg, one_div, inv_pow] using h
    have hderiv := ((hi.pow (n + 1)).const_mul (n.factorial : ℝ)).deriv
    simp only [Pi.pow_apply] at hderiv
    rw [hderiv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    simp only [Nat.add_sub_cancel]
    ring

private theorem wickCoordinate_exp_integrable {I : Type*} [Fintype I] (i : I) {t : ℝ} (ht : t < 1) :
    Integrable (fun x ↦ Real.exp (t * ‖coordinate i x‖ ^ 2)) (law I) := by
  classical
  have hi (j : I) : (Pi.single i t : I → ℝ) j < 1 := by
    by_cases e : j = i
    · simp [e, ht]
    · simp [e]
  have he (x : Sample I) : (∑ j : I, (Pi.single i t : I → ℝ) j * ‖coordinate j x‖ ^ 2) =
      t * ‖coordinate i x‖ ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ e ↦ by simp [e]) (by simp)]
    simp
  simpa only [he] using integrable_exp_sum_mul_norm_coordinate_sq (Pi.single i t) hi

/-- Every radial moment is the factorial, in the normalization `E |g|² = 1`. -/
theorem wickCoordinate_norm_even_moment {I : Type*} [Fintype I] (i : I) (n : ℕ) :
    (∫ x, (‖coordinate i x‖ ^ 2) ^ n ∂law I) = (n.factorial : ℝ) := by
  let X := fun x : Sample I ↦ ‖coordinate i x‖ ^ 2
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X (law I)) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) fun _ h ↦ wickCoordinate_exp_integrable i h
  have hmgf : mgf X (law I) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (1 - t)⁻¹ :=
    Filter.Eventually.mono (Iio_mem_nhds zero_lt_one) fun _ h ↦ integral_exp_mul_norm_coordinate_sq i h
  change (∫ x, X x ^ n ∂law I) = _
  calc
    _ = iteratedDeriv n (mgf X (law I)) 0 := (iteratedDeriv_mgf_zero h0 n).symm
    _ = _ := by rw [hmgf.iteratedDeriv_eq n, iteratedDeriv_inv_one_sub n zero_lt_one]; simp

private def wickRotate {I : Type*} [Fintype I] (z : ℂ) (hz : ‖z‖ = 1) :
    Sample I ≃ₗᵢ[ℝ] Sample I := by
  let e := LinearEquiv.smulOfNeZero ℂ (EuclideanSpace ℂ I) z (fun h ↦ by simp [h] at hz)
  let e' : EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I :=
    { e.restrictScalars ℝ with
      norm_map' := fun x ↦ by change ‖z • x‖ = ‖x‖; rw [norm_smul, hz, one_mul] }
  exact sampleEquiv.trans (e'.trans sampleEquiv.symm)

private theorem wickRotate_coordinate {I : Type*} [Fintype I] (i : I) (z : ℂ) (hz : ‖z‖ = 1)
    (x : Sample I) : coordinate i (wickRotate z hz x) = z * coordinate i x := by
  have hx : sampleEquiv (wickRotate z hz x) = z • sampleEquiv x := by
    unfold wickRotate
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hre := congrFun (coordinate_eq (wickRotate z hz x)) i
  have hre' := congrFun (coordinate_eq x) i
  rw [hre, hre', hx]
  change ((Real.sqrt 2 : ℂ)⁻¹) * (z * (sampleEquiv x) i) =
    z * (((Real.sqrt 2 : ℂ)⁻¹) * (sampleEquiv x) i)
  ring

private theorem wickPhase_flip (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m * conj z ^ n = -1 := by
  let θ := Real.pi / ((m : ℝ) - n)
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hconj : conj z = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    dsimp only [z]
    rw [← Complex.exp_conj]
    simp
  refine ⟨z, hz, ?_⟩
  rw [hconj]
  dsimp only [z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
  apply congrArg Complex.exp
  have he : (m : ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  unfold θ
  push_cast
  field_simp [he]
  ring

/-- Circular symmetry kills unequal powers of a coordinate and its conjugate. -/
theorem wickCoordinate_mixed_moment {I : Type*} [Fintype I] (i : I) (m n : ℕ) :
    (∫ x, coordinate i x ^ m * conj (coordinate i x) ^ n ∂law I) =
      if m = n then (m.factorial : ℂ) else 0 := by
  by_cases h : m = n
  · subst n
    simp_rw [← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow, ite_true]
    rw [integral_complex_ofReal, wickCoordinate_norm_even_moment i m, Complex.ofReal_natCast]
  · rw [ite_eq_right h]
    obtain ⟨z, hz, hzflip⟩ := wickPhase_flip m n h
    let e := wickRotate (I := I) z hz
    have he : MeasurePreserving e (law I) (law I) := ⟨e.continuous.measurable, stdGaussian_map e⟩
    have heq := he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x ↦ coordinate i x ^ m * conj (coordinate i x) ^ n)
    have hflip (x : Sample I) : coordinate i (e x) ^ m * conj (coordinate i (e x)) ^ n =
        (-1 : ℂ) * (coordinate i x ^ m * conj (coordinate i x) ^ n) := by
      rw [wickRotate_coordinate i z hz x, map_mul]
      simp only [mul_pow]
      calc
        _ = (z ^ m * conj z ^ n) * (coordinate i x ^ m * conj (coordinate i x) ^ n) := by ring
        _ = _ := by rw [hzflip]
    simp_rw [hflip, integral_const_mul, neg_one_mul] at heq
    exact neg_eq_self.mp heq

private theorem continuous_wickCoordinate {I : Type*} [Fintype I] (i : I) :
    Continuous (coordinate i) := by
  change Continuous (fun x : Sample I ↦ coordinate i x)
  simp_rw [coordinate_apply]
  fun_prop

theorem wickCoordinate_mixed_integrable {I : Type*} [Fintype I] (i : I) (m n : ℕ) :
    Integrable (fun x ↦ coordinate i x ^ m * conj (coordinate i x) ^ n) (law I) := by
  have hc := continuous_wickCoordinate i
  have hf : Continuous (fun x : Sample I ↦ coordinate i x ^ m * conj (coordinate i x) ^ n) := by fun_prop
  apply (integrable_norm_iff hf.aestronglyMeasurable).mp
  simp only [norm_mul, norm_pow, RCLike.norm_conj, ← pow_add]
  exact (memLp_coordinate i (m + n : ℕ) (by simp)).integrable_norm_pow'

private def pairMonomial (m n : ℕ) (a : ℝ × ℝ) : ℂ :=
  let z := pairComplex a / (Real.sqrt 2 : ℝ)
  z ^ m * conj z ^ n

private theorem continuous_pairMonomial (m n : ℕ) : Continuous (pairMonomial m n) := by
  have hp : Continuous pairComplex := Complex.equivRealProdCLM.symm.continuous
  unfold pairMonomial
  fun_prop

private theorem wickPair_mixed_integrable (m n : ℕ) :
    Integrable (pairMonomial m n) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ν := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hEval : MeasurePreserving (fun a : Fin 1 → ℝ × ℝ ↦ a 0) (rectanglePairLaw (Fin 1)) ν :=
    measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0
  apply (hEval.integrable_comp (continuous_pairMonomial m n).aestronglyMeasurable).mp
  have h := pairSample_measurePreserving.integrable_comp_of_integrable
    (wickCoordinate_mixed_integrable (0 : Fin 1) m n)
  change Integrable (fun a : Fin 1 → ℝ × ℝ ↦ pairMonomial m n (a 0)) (rectanglePairLaw (Fin 1))
  change Integrable (fun a : Fin 1 → ℝ × ℝ ↦
    coordinate 0 (pairSample a) ^ m * conj (coordinate 0 (pairSample a)) ^ n) (rectanglePairLaw (Fin 1)) at h
  simpa only [pairSample_coordinate, pairMonomial] using h

private theorem wickPair_mixed_moment (m n : ℕ) :
    (∫ a, pairMonomial m n a ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      if m = n then (m.factorial : ℂ) else 0 := by
  let ν := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hEval : MeasurePreserving (fun a : Fin 1 → ℝ × ℝ ↦ a 0) (rectanglePairLaw (Fin 1)) ν :=
    measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0
  let f (x : Sample (Fin 1)) := coordinate 0 x ^ m * conj (coordinate 0 x) ^ n
  have hf : Continuous f := by
    have hc := continuous_wickCoordinate (0 : Fin 1)
    unfold f
    fun_prop
  calc
    _ = ∫ a, pairMonomial m n (a 0) ∂rectanglePairLaw (Fin 1) := by
      change (∫ a, pairMonomial m n a ∂ν) = _
      rw [← hEval.map_eq, integral_map hEval.measurable.aemeasurable
        (continuous_pairMonomial m n).aestronglyMeasurable]
    _ = ∫ x, f x ∂law (Fin 1) := by
      rw [← (pairSample_measurePreserving (I := Fin 1)).map_eq,
        integral_map pairSample_measurePreserving.measurable.aemeasurable hf.aestronglyMeasurable]
      simp only [f, pairSample_coordinate, pairMonomial]
    _ = _ := wickCoordinate_mixed_moment (0 : Fin 1) m n

/-- Products of monomials in distinct Gaussian entries factor exactly, including
the zeros caused by unequal conjugate multiplicities. -/
theorem wickCoordinate_joint_moment {I : Type*} [Fintype I] (m n : I → ℕ) :
    (∫ x, ∏ i, coordinate i x ^ m i * conj (coordinate i x) ^ n i ∂law I) =
      ∏ i, if m i = n i then ((m i).factorial : ℂ) else 0 := by
  have hf : Continuous (fun x : Sample I ↦ ∏ i, coordinate i x ^ m i * conj (coordinate i x) ^ n i) := by
    have hc := fun i : I ↦ continuous_wickCoordinate i
    fun_prop
  rw [← (pairSample_measurePreserving (I := I)).map_eq,
    integral_map pairSample_measurePreserving.measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [pairSample_coordinate]
  change (∫ x, ∏ i, pairMonomial (m i) (n i) (x i) ∂rectanglePairLaw I) = _
  rw [rectanglePairLaw, integral_fintype_prod_eq_prod (fun i ↦ pairMonomial (m i) (n i))]
  simp_rw [wickPair_mixed_moment]

theorem wickCoordinate_joint_integrable {I : Type*} [Fintype I] (m n : I → ℕ) :
    Integrable (fun x ↦ ∏ i, coordinate i x ^ m i * conj (coordinate i x) ^ n i) (law I) := by
  have hf : Continuous (fun x : Sample I ↦ ∏ i, coordinate i x ^ m i * conj (coordinate i x) ^ n i) := by
    have hc := fun i : I ↦ continuous_wickCoordinate i
    fun_prop
  apply (pairSample_measurePreserving.integrable_comp hf.aestronglyMeasurable).mp
  have hp : Integrable (fun x : I → ℝ × ℝ ↦ ∏ i, pairMonomial (m i) (n i) (x i))
      (rectanglePairLaw I) :=
    Integrable.fintype_prod (μ := fun _ : I ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
      (fun i ↦ wickPair_mixed_integrable (m i) (n i))
  refine hp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, pairSample_coordinate, pairMonomial]

end PEPSProofs.ReadoutBorn
