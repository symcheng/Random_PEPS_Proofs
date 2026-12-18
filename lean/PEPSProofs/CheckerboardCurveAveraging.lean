import PEPSProofs.CheckerboardCurveFine
import PEPSProofs.CheckerboardWardFubini
import PEPSProofs.CheckerboardRootHaarAction

/-! Average the root observables using a rotation of the same Gaussian site draw. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open TopologicalSpace

theorem cbCurve_recover_integral {Ω K : Type*} [MeasurableSpace Ω]
    [TopologicalSpace K] [MetrizableSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [CompactSpace K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure K) [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {g : K → Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hc : ∀ z, Continuous fun u ↦ g u z)
    (hr : ∀ u, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ g u = f ∘ R)
    (hi : Integrable (fun z ↦ ∫ u, g u z ∂ν) μ)
    (hl : (∫ z, ∫ u, g u z ∂ν ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ C := by
  have hm : Measurable (Function.uncurry g) := by
    apply measurable_uncurry_of_continuous_of_measurable hc
    intro u
    obtain ⟨R, hR, he⟩ := hr u
    rw [he]
    exact hf.comp hR.measurable
  have hp (z : Ω) (u : K) : 0 ≤ g u z := by
    obtain ⟨R, _, he⟩ := hr u
    rw [he]
    exact hn _
  have hj : Integrable (Function.uncurry g) (ν.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun z ↦ (hc z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _ _)]
      exact hi
  obtain ⟨u, hu⟩ := hj.prod_right_ae.exists
  obtain ⟨R, hR, he⟩ := hr u
  have hfi : Integrable f μ := (hR.integrable_comp hf.aestronglyMeasurable).mp
    (show Integrable (f ∘ R) μ from he ▸ (show Integrable (g u) μ from hu))
  exact ⟨hfi, (cbWard_average_preserving ν hf hfi hc hr).2.symm.trans_le hl⟩

open FrontierTracelessBasis (Direction numberedObservable)

variable {I : Type*} [Fintype I] {a o d : ℕ}

def cbCurveTests (a o : ℕ) (X : Matrix (Fin (a * d ^ o)) (Fin (a * d ^ o)) ℂ)
    (W : unitaryGroup (Fin (a * d ^ o)) ℂ) :=
  ∑ q : Fin o → Direction d,
    ‖checkerboardRootHaarReadout X (FrontierHaar.bathLift a (numberedObservable q)) W‖ ^ 2

theorem cbCurve_tests_continuous (X : Matrix (Fin (a * d ^ o)) (Fin (a * d ^ o)) ℂ) :
    Continuous (cbCurveTests a o X) := by
  unfold cbCurveTests
  refine continuous_finsetSum _ fun q _ ↦ ?_
  simp only [checkerboardRootHaarReadout, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine (continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))).norm.pow 2
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (continuous_finsetSum _ fun l _ ↦ (TensorPower.continuous_unitary_apply _ j l).mul
      continuous_const).mul (TensorPower.continuous_unitary_apply _ i k).star)

def cbCurveTestScore (a o : ℕ) (S D : Matrix I I ℂ) (g : Sample (Fin (a * d ^ o) × I))
    (W : unitaryGroup (Fin (a * d ^ o)) ℂ) :=
  let X := deletionRowOutput S g
  let Y := deletionRowOutput D g
  cbCurveTests a o (X.trace • Y - Y.trace • X) W / X.trace.re ^ 3

theorem cbCurve_test_rotate (S D : Matrix I I ℂ) {g h : Sample (Fin (a * d ^ o) × I)}
    (W : unitaryGroup (Fin (a * d ^ o)) ℂ)
    (he : ∀ A, deletionRowOutput A h = W.valᴴ * deletionRowOutput A g * W.val) :
    cbCurveTestScore a o S D h 1 = cbCurveTestScore a o S D g W := by
  have ht (A : Matrix I I ℂ) : (deletionRowOutput A h).trace = (deletionRowOutput A g).trace := by
    rw [he, Matrix.trace_mul_cycle, show W.val * W.valᴴ = 1 from Unitary.coe_mul_star_self W,
      Matrix.one_mul]
  dsimp only [cbCurveTestScore]
  rw [ht, ht]
  refine congrArg (· / _) ?_
  unfold cbCurveTests
  refine sum_congr rfl fun q _ ↦ ?_
  rw [checkerboardRootHaarReadout_eq_conjugated, checkerboardRootHaarReadout_eq_conjugated]
  simp only [he, show (1 : unitaryGroup (Fin (a * d ^ o)) ℂ).val = 1 from rfl, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem cbCurve_test_mean [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S D : Matrix I I ℂ)
    (g : Ω → Sample (Fin (a * d ^ o) × I)) (r f : Ω → ℝ) {w C : ℝ} (hw : 0 ≤ w)
    (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (he : ∀ z, f z = w * cbCurveTestScore a o S D (g z) 1 / r z)
    (hr : ∀ W : unitaryGroup (Fin (a * d ^ o)) ℂ,
      ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧
      ∀ z, r (R z) = r z ∧ ∀ A, deletionRowOutput A (g (R z)) =
        W.valᴴ * deletionRowOutput A (g z) * W.val)
    (hi : Integrable (fun z ↦ cbCurveFine a o S D (g z) / r z) μ)
    (hl : (∫ z, cbCurveFine a o S D (g z) / r z ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ w * C := by
  let q := fun W z ↦ w * cbCurveTestScore a o S D (g z) W / r z
  have hav (z : Ω) : (∫ W, q W z ∂unitaryHaar (Fin (a * d ^ o))) =
      w * (cbCurveFine a o S D (g z) / r z) := by
    unfold q
    rw [integral_div, integral_const_mul, mul_div_assoc]
    rfl
  let J := Fin (a * d ^ o)
  let _ : MetrizableSpace (Matrix J J ℂ) := inferInstanceAs (MetrizableSpace (J → J → ℂ))
  let _ : MetrizableSpace (unitaryGroup J ℂ) :=
    MetrizableSpace.subtype (unitaryGroup J ℂ : Set (Matrix J J ℂ))
  apply cbCurve_recover_integral (unitaryHaar (Fin (a * d ^ o))) (g := q) hf hn
  · intro z
    exact (continuous_const.mul ((cbCurve_tests_continuous _).div_const _)).div_const _
  · intro W
    obtain ⟨R, hR, hh⟩ := hr W
    refine ⟨R, hR, funext fun z ↦ ?_⟩
    rw [Function.comp_apply, he, (hh z).1, cbCurve_test_rotate S D W (hh z).2]
  · simp_rw [hav]
    exact hi.const_mul _
  · simp_rw [hav]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hl hw

end PEPSProofs.ReadoutBorn
