import PEPSProofs.FrontierHaar
import PEPSProofs.FrontierFiveBasis
import PEPSProofs.FrontierCharges
import PEPSProofs.GaussianDeletionScalar
import QICLean.Algebra.HermitianTracePower
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent Haar endpoint averages on a normalized augmented boundary. -/

open MeasureTheory Matrix QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

namespace PEPSProofs.FrontierHaar

noncomputable section

/-- The selected legs and bath of one endpoint, including the finite local
traceless family used in the Hilbert--Schmidt coordinates. -/
structure Endpoint (D : ℕ := 5) where
  bath : ℕ
  selected : ℕ
  dim_gt_one : 1 < bath * D ^ selected
  observable : Fin ((D ^ 2 - 1) ^ selected) → Matrix (Fin (D ^ selected)) (Fin (D ^ selected)) ℂ
  hermitian : ∀ j, (observable j).IsHermitian
  traceless : ∀ j, (observable j).trace = 0
  normalized : ∀ j, ‖observable j‖ ^ 2 = 1

/-- The endpoint observable family supplied by the actual product basis. -/
def Endpoint.ofBasis (D : ℕ) [NeZero D] (bath selected : ℕ) (hSelected : 0 < selected)
    (hDim : 1 < bath * D ^ selected) : Endpoint D where
  bath := bath
  selected := selected
  dim_gt_one := hDim
  observable j := FrontierTracelessBasis.numberedObservable (FrontierTracelessBasis.directionsEquiv D selected j)
  hermitian j := FrontierTracelessBasis.numberedObservable_hermitian (FrontierTracelessBasis.directionsEquiv D selected j)
  traceless j := FrontierTracelessBasis.numberedObservable_trace hSelected (FrontierTracelessBasis.directionsEquiv D selected j)
  normalized j := FrontierTracelessBasis.numberedObservable_frobenius_sq (FrontierTracelessBasis.directionsEquiv D selected j)

/-- The bond-five endpoint observable family. -/
def Endpoint.ofFiveBasis (bath selected : ℕ) (hSelected : 0 < selected)
    (hDim : 1 < bath * 5 ^ selected) : Endpoint 5 :=
  Endpoint.ofBasis 5 bath selected hSelected hDim

variable {D : ℕ}

abbrev Endpoint.Dim (e : Endpoint D) := e.bath * D ^ e.selected

def Endpoint.factor (e : Endpoint D) : ℝ :=
  (e.bath : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ e.selected / ((e.Dim : ℝ) ^ 2 - 1)

theorem Endpoint.factor_nonneg (e : Endpoint D) : 0 ≤ e.factor := by
  have h : (1 : ℝ) < e.Dim := by exact_mod_cast e.dim_gt_one
  have h' := mul_lt_mul_of_pos_left h (zero_lt_one.trans h)
  apply div_nonneg (by positivity)
  nlinarith

private def spectatorBlock {n : ℕ} {S : Type*} (A : Matrix (Fin n × S) (Fin n × S) ℂ)
    (x y : S) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ A (i, x) (j, y)

/-- Read out the first endpoint with a fixed lifted observable. -/
def readEndpoint {n : ℕ} {S : Type*} (A : Matrix (Fin n × S) (Fin n × S) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : Matrix S S ℂ :=
  fun x y ↦ (spectatorBlock A x y * B).trace

private theorem readEndpoint_sub {n : ℕ} {S : Type*} (A C : Matrix (Fin n × S) (Fin n × S) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    readEndpoint (A - C) B = readEndpoint A B - readEndpoint C B := by
  ext x y
  have hsplit : spectatorBlock (A - C) x y = spectatorBlock A x y - spectatorBlock C x y := by
    ext i j
    rfl
  simp only [readEndpoint, Matrix.sub_apply, hsplit, sub_mul, Matrix.trace_sub]

private theorem continuous_readEndpoint {n : ℕ} {S : Type*} :
    Continuous fun AB : Matrix (Fin n × S) (Fin n × S) ℂ × Matrix (Fin n) (Fin n) ℂ ↦
      readEndpoint AB.1 AB.2 := by
  apply continuous_pi_iff.mpr
  intro x
  apply continuous_pi_iff.mpr
  intro y
  simp only [readEndpoint, spectatorBlock, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

def Endpoint.rotated (e : Endpoint D) (j : Fin ((D ^ 2 - 1) ^ e.selected))
    (U : unitaryGroup (Fin e.Dim) ℂ) : Matrix (Fin e.Dim) (Fin e.Dim) ℂ :=
  (U : Matrix _ _ ℂ) * bathLift e.bath (e.observable j) * (star U : Matrix _ _ ℂ)

private theorem Endpoint.continuous_rotated (e : Endpoint D) (j : Fin ((D ^ 2 - 1) ^ e.selected)) :
    Continuous (e.rotated j) := by
  unfold Endpoint.rotated
  exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star

private theorem sum_spectatorBlock_frobenius_sq {n : ℕ} {S : Type*} [Fintype S]
    (A : Matrix (Fin n × S) (Fin n × S) ℂ) : (∑ x, ∑ y, ‖spectatorBlock A x y‖ ^ 2) = ‖A‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_sum, spectatorBlock, Fintype.sum_prod_type]
  have hs (x : S) : (∑ y, ∑ i, ∑ j, ‖A (i, x) (j, y)‖ ^ 2) =
      ∑ i, ∑ j, ∑ y, ‖A (i, x) (j, y)‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]

theorem Endpoint.integrable_readEnergy (e : Endpoint D) {S : Type*} [Fintype S]
    (A : Matrix (Fin e.Dim × S) (Fin e.Dim × S) ℂ) :
    Integrable (fun U ↦ ∑ j, ‖readEndpoint A (e.rotated j U)‖ ^ 2) (unitaryHaar (Fin e.Dim)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply continuous_finsetSum
  intro j _
  exact ((continuous_readEndpoint.comp (continuous_const.prodMk (e.continuous_rotated j))).norm.pow 2)

/-- One independent endpoint with any finite spectator register pays
its single-output Haar factor. -/
theorem Endpoint.integral_readEnergy_le (e : Endpoint D) {S : Type*} [Fintype S]
    (A : Matrix (Fin e.Dim × S) (Fin e.Dim × S) ℂ) :
    (∫ U, ∑ j, ‖readEndpoint A (e.rotated j U)‖ ^ 2 ∂(unitaryHaar (Fin e.Dim))) ≤
      e.factor * ‖A‖ ^ 2 := by
  have hterms (x y : S) (j : Fin ((D ^ 2 - 1) ^ e.selected)) : Integrable
      (fun U ↦ ‖(spectatorBlock A x y * e.rotated j U).trace‖ ^ 2) (unitaryHaar (Fin e.Dim)) :=
    integrable_haar_squared_readout _ _
  have hblock (x y : S) :
      (∫ U, ∑ j, ‖(spectatorBlock A x y * e.rotated j U).trace‖ ^ 2 ∂(unitaryHaar (Fin e.Dim))) ≤
        e.factor * ‖spectatorBlock A x y‖ ^ 2 := by
    have h := haar_spectator_coordinate_sum e.dim_gt_one
      (spectatorBlock A x y) e.observable e.hermitian e.traceless e.normalized
    rw [show (∫ U, ∑ j, ‖(spectatorBlock A x y * e.rotated j U).trace‖ ^ 2
        ∂(unitaryHaar (Fin e.Dim))) = e.factor *
          (‖spectatorBlock A x y‖ ^ 2 - ‖(spectatorBlock A x y).trace‖ ^ 2 / (e.Dim : ℝ)) from
            by simpa only [Endpoint.factor, Endpoint.rotated, Fintype.card_fin, Nat.cast_pow] using h]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) e.factor_nonneg
  have hcoor (U : unitaryGroup (Fin e.Dim) ℂ) :
      (∑ j, ‖readEndpoint A (e.rotated j U)‖ ^ 2) =
      ∑ x, ∑ y, ∑ j, ‖(spectatorBlock A x y * e.rotated j U).trace‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_sq_eq_sum, readEndpoint]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  simp_rw [hcoor]
  rw [integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ fun y _ ↦
    integrable_finsetSum _ fun j _ ↦ hterms x y j)]
  simp_rw [integral_finsetSum _ (fun y _ ↦ integrable_finsetSum _ fun j _ ↦ hterms _ y j)]
  rw [← sum_spectatorBlock_frobenius_sq A]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hblock x y

/-- The joint augmented row indices of an ordered list of endpoints. -/
def BoundaryIndex : List (Endpoint D) → Type
  | [] => Unit
  | e :: es => Fin e.Dim × BoundaryIndex es

instance (es : List (Endpoint D)) : Fintype (BoundaryIndex es) := by
  induction es with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons e es ih => exact inferInstanceAs (Fintype (Fin e.Dim × BoundaryIndex es))

instance (es : List (Endpoint D)) : DecidableEq (BoundaryIndex es) := by
  induction es with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons e es ih => exact inferInstanceAs (DecidableEq (Fin e.Dim × BoundaryIndex es))

/-- One independent matrix unitary for each endpoint. -/
def BoundarySample : List (Endpoint D) → Type
  | [] => Unit
  | e :: es => unitaryGroup (Fin e.Dim) ℂ × BoundarySample es

instance (es : List (Endpoint D)) : TopologicalSpace (BoundarySample es) := by
  induction es with
  | nil => exact inferInstanceAs (TopologicalSpace Unit)
  | cons e es ih => exact inferInstanceAs (TopologicalSpace (unitaryGroup (Fin e.Dim) ℂ × BoundarySample es))

instance (es : List (Endpoint D)) : MeasurableSpace (BoundarySample es) := by
  induction es with
  | nil => exact inferInstanceAs (MeasurableSpace Unit)
  | cons e es ih => exact inferInstanceAs (MeasurableSpace (unitaryGroup (Fin e.Dim) ℂ × BoundarySample es))

instance (es : List (Endpoint D)) : SecondCountableTopology (BoundarySample es) := by
  induction es with
  | nil => exact inferInstanceAs (SecondCountableTopology Unit)
  | cons e es ih =>
    let _ : SecondCountableTopology (Matrix (Fin e.Dim) (Fin e.Dim) ℂ) :=
      inferInstanceAs (SecondCountableTopology (Fin e.Dim → Fin e.Dim → ℂ))
    let _ : SecondCountableTopology (unitaryGroup (Fin e.Dim) ℂ) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    exact inferInstanceAs (SecondCountableTopology (unitaryGroup (Fin e.Dim) ℂ × BoundarySample es))

instance (es : List (Endpoint D)) : BorelSpace (BoundarySample es) := by
  induction es with
  | nil => exact inferInstanceAs (BorelSpace Unit)
  | cons e es ih => exact inferInstanceAs (BorelSpace (unitaryGroup (Fin e.Dim) ℂ × BoundarySample es))

instance (es : List (Endpoint D)) : CompactSpace (BoundarySample es) := by
  induction es with
  | nil => exact inferInstanceAs (CompactSpace Unit)
  | cons e es ih => exact inferInstanceAs (CompactSpace (unitaryGroup (Fin e.Dim) ℂ × BoundarySample es))

/-- Product of actual normalized Haar laws, with no common rotation variable. -/
def boundaryHaar : (es : List (Endpoint D)) → Measure (BoundarySample es)
  | [] => Measure.dirac ()
  | e :: es => (unitaryHaar (Fin e.Dim)).prod (boundaryHaar es)

instance (es : List (Endpoint D)) : IsProbabilityMeasure (boundaryHaar es) := by
  induction es with
  | nil => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | cons e es ih => exact inferInstanceAs
      (IsProbabilityMeasure ((unitaryHaar (Fin e.Dim)).prod (boundaryHaar es)))

abbrev BoundaryMatrix (es : List (Endpoint D)) := Matrix (BoundaryIndex es) (BoundaryIndex es) ℂ

def boundaryEnergy : (es : List (Endpoint D)) → BoundaryMatrix es → BoundarySample es → ℝ
  | [], A, _ => ‖A‖ ^ 2
  | e :: es, A, sample =>
    ∑ j, boundaryEnergy es (readEndpoint A (e.rotated j sample.1)) sample.2

theorem boundaryEnergy_nonneg (es : List (Endpoint D)) (A : BoundaryMatrix es) (U : BoundarySample es) :
    0 ≤ boundaryEnergy es A U := by
  induction es with
  | nil => exact sq_nonneg _
  | cons e es ih => exact Finset.sum_nonneg fun j _ => ih _ _

private theorem continuous_boundaryEnergy (es : List (Endpoint D)) :
    Continuous fun x : BoundaryMatrix es × BoundarySample es ↦ boundaryEnergy es x.1 x.2 := by
  induction es with
  | nil => exact continuous_fst.norm.pow 2
  | cons e es ih =>
    simp only [boundaryEnergy]
    apply continuous_finsetSum
    intro j _
    exact ih.comp ((continuous_readEndpoint.comp
      (continuous_fst.prodMk ((e.continuous_rotated j).comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))

theorem integrable_boundaryEnergy (es : List (Endpoint D)) (A : BoundaryMatrix es) :
    Integrable (boundaryEnergy es A) (boundaryHaar es) :=
  ((continuous_boundaryEnergy es).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def boundaryFactor (es : List (Endpoint D)) : ℝ :=
  (es.map Endpoint.factor).prod

theorem boundaryFactor_nonneg (es : List (Endpoint D)) : 0 ≤ boundaryFactor es := by
  induction es with
  | nil => simp [boundaryFactor]
  | cons e es ih => exact mul_nonneg e.factor_nonneg ih

/-- Tensorization of the normalized Haar average across all endpoints. -/
theorem integral_boundaryEnergy_le (es : List (Endpoint D)) (A : BoundaryMatrix es) :
    (∫ U, boundaryEnergy es A U ∂(boundaryHaar es)) ≤ boundaryFactor es * ‖A‖ ^ 2 := by
  induction es with
  | nil => simp [boundaryEnergy, boundaryFactor]
  | cons e es ih =>
    have hInt : Integrable (fun uv : unitaryGroup (Fin e.Dim) ℂ × BoundarySample es ↦
        boundaryEnergy (e :: es) A uv) ((unitaryHaar (Fin e.Dim)).prod (boundaryHaar es)) :=
      integrable_boundaryEnergy (e :: es) A
    change (∫ U : unitaryGroup (Fin e.Dim) ℂ × BoundarySample es, boundaryEnergy (e :: es) A U
      ∂((unitaryHaar (Fin e.Dim)).prod (boundaryHaar es))) ≤ _
    rw [integral_prod _ hInt]
    have hIntBound := (e.integrable_readEnergy A).const_mul (boundaryFactor es)
    calc
      _ ≤ ∫ U, boundaryFactor es * (∑ j, ‖readEndpoint A (e.rotated j U)‖ ^ 2)
          ∂(unitaryHaar (Fin e.Dim)) := by
        apply integral_mono hInt.integral_prod_left hIntBound
        intro U
        simp only [boundaryEnergy]
        rw [integral_finsetSum _ (fun j _ ↦ integrable_boundaryEnergy es (readEndpoint A (e.rotated j U))),
          Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ ih _
      _ = boundaryFactor es * (∫ U, ∑ j, ‖readEndpoint A (e.rotated j U)‖ ^ 2
          ∂(unitaryHaar (Fin e.Dim))) := integral_const_mul _ _
      _ ≤ boundaryFactor es * (e.factor * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (e.integral_readEnergy_le A) (boundaryFactor_nonneg es)
      _ = _ := by simp only [boundaryFactor, List.map_cons, List.prod_cons]; ring

theorem boundaryEnergy_sub_le (es : List (Endpoint D)) (A B : BoundaryMatrix es) (sample : BoundarySample es) :
    boundaryEnergy es (A - B) sample ≤ 2 * boundaryEnergy es A sample + 2 * boundaryEnergy es B sample := by
  induction es with
  | nil =>
    simp only [boundaryEnergy]
    have hnorm : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  | cons e es ih =>
    change Matrix (Fin e.Dim × BoundaryIndex es) (Fin e.Dim × BoundaryIndex es) ℂ at A B
    change unitaryGroup (Fin e.Dim) ℂ × BoundarySample es at sample
    change (∑ j, boundaryEnergy es (readEndpoint (A - B) (e.rotated j sample.1)) sample.2) ≤
      2 * (∑ j, boundaryEnergy es (readEndpoint A (e.rotated j sample.1)) sample.2) +
        2 * (∑ j, boundaryEnergy es (readEndpoint B (e.rotated j sample.1)) sample.2)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [readEndpoint_sub]
    exact ih _ _ _

theorem frobenius_sq_le_one_of_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (htrace : A.trace = 1) : ‖A‖ ^ 2 ≤ 1 := by
  have hsum : (∑ i, hA.isHermitian.eigenvalues i) = 1 := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    simpa [htrace, Complex.re_sum] using h.symm
  rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hA.isHermitian.eq,
    ← pow_two, hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun i _ ↦ hA.eigenvalues_nonneg i)
  simpa [hsum] using h

/-- Averaging a normalized boundary over independent endpoint rotations
costs at most the product of the endpoint factors, even when the boundary
and the rotation-invariant scalar weight depend on the same original sample. -/
theorem integral_weighted_boundaryEnergy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (es : List (Endpoint D)) (σ : Ω → BoundaryMatrix es) (w : Ω → ℝ)
    (hσ : Measurable σ) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (hwInt : Integrable w μ)
    (hPos : ∀ᵐ x ∂μ, (σ x).PosSemidef) (hTrace : ∀ᵐ x ∂μ, (σ x).trace = 1) :
    let f := fun q : Ω × BoundarySample es => w q.1 * boundaryEnergy es (σ q.1) q.2
    Integrable f (μ.prod (boundaryHaar es)) ∧
      (∫ q, f q ∂(μ.prod (boundaryHaar es))) ≤ boundaryFactor es * ∫ x, w x ∂μ := by
  intro f
  let ν := boundaryHaar es
  have hf : Measurable f := (hw.comp measurable_fst).mul ((continuous_boundaryEnergy es).measurable.comp
    ((hσ.comp measurable_fst).prodMk measurable_snd))
  have hfA : AEStronglyMeasurable f (μ.prod ν) := hf.aestronglyMeasurable
  have hSlice (x : Ω) : Integrable (fun y => f (x, y)) ν :=
    (integrable_boundaryEnergy es (σ x)).const_mul (w x)
  have hF₀ (x : Ω) (y : BoundarySample es) : 0 ≤ f (x, y) :=
    mul_nonneg (hw₀ x) (boundaryEnergy_nonneg es (σ x) y)
  have hAvg : ∀ᵐ x ∂μ, (∫ y, boundaryEnergy es (σ x) y ∂ν) ≤ boundaryFactor es := by
    filter_upwards [hPos, hTrace] with x hx htrace
    exact (integral_boundaryEnergy_le es (σ x)).trans
      (mul_le_of_le_one_right (boundaryFactor_nonneg es) (frobenius_sq_le_one_of_density (σ x) hx htrace))
  have hDom : ∀ᵐ x ∂μ, (∫ y, f (x, y) ∂ν) ≤ boundaryFactor es * w x := by
    filter_upwards [hAvg] with x hx
    change (∫ y, w x * boundaryEnergy es (σ x) y ∂ν) ≤ _
    rw [integral_const_mul, mul_comm (boundaryFactor es)]
    exact mul_le_mul_of_nonneg_left hx (hw₀ x)
  have hAvgNorm : Integrable (fun x => ∫ y, ‖f (x, y)‖ ∂ν) μ := by
    apply (hwInt.const_mul (boundaryFactor es)).mono' hfA.norm.integral_prod_right'
    filter_upwards [hDom] with x hx
    simp_rw [Real.norm_of_nonneg (hF₀ x _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hF₀ x))]
    exact hx
  have hInt : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hfA).mpr ⟨ae_of_all _ hSlice, hAvgNorm⟩
  refine ⟨hInt, ?_⟩
  calc
    _ = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := integral_prod f hInt
    _ ≤ ∫ x, boundaryFactor es * w x ∂μ :=
      integral_mono_ae hInt.integral_prod_left (hwInt.const_mul (boundaryFactor es)) hDom
    _ = _ := integral_const_mul _ _

/-- The Gaussian scalar charge after the independent Haar averages. The
unrotated boundary may depend on the entire original Gaussian sample. -/
theorem integral_weighted_deletion_scalar_le {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {k : ℕ} (hk : 2 < k)
    (es : List (Endpoint D)) (T T' : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef)
    (hTtrace : T.trace = 1) (hT'trace : T'.trace = 1)
    (σ : Sample (Fin k × I) → BoundaryMatrix es) (hσ : Measurable σ)
    (hPos : ∀ᵐ g ∂law (Fin k × I), (σ g).PosSemidef) (hTrace : ∀ᵐ g ∂law (Fin k × I), (σ g).trace = 1) :
    let μ := law (Fin k × I)
    let w := fun g : Sample (Fin k × I) => Complex.normSq
      ((deletionJointOutput (T - T') g).trace / ((deletionJointOutput T g).trace.re : ℂ))
    let f := fun q : Sample (Fin k × I) × BoundarySample es => w q.1 * boundaryEnergy es (σ q.1) q.2
    Integrable f (μ.prod (boundaryHaar es)) ∧
      (∫ q, f q ∂(μ.prod (boundaryHaar es))) ≤ boundaryFactor es *
        (((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) *
          ∑ j : I × I, Complex.normSq (Matrix.partialTraceRight (T - T') j.1 j.2)) := by
  intro μ w f
  have hScalar := (deletion_scalar_joint_bound hk T T' hT hTtrace hT'trace).2
  obtain ⟨hInt, hExpect⟩ := integral_weighted_boundaryEnergy_le (μ := μ) es σ w hσ
    (measurable_deletion_scalar_joint T T') (fun _ => Complex.normSq_nonneg _) hScalar.1 hPos hTrace
  exact ⟨hInt, hExpect.trans (mul_le_mul_of_nonneg_left hScalar.2 (boundaryFactor_nonneg es))⟩

/-- Two normalized boundaries under a common independent Haar rotation have
squared difference bounded by four times the product of endpoint factors. -/
theorem integral_boundaryEnergy_density_sub_le (es : List (Endpoint D)) (A B : BoundaryMatrix es)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htraceA : A.trace = 1) (htraceB : B.trace = 1) :
    (∫ U, boundaryEnergy es (A - B) U ∂(boundaryHaar es)) ≤ 4 * boundaryFactor es := by
  have hAmean := integral_boundaryEnergy_le es A
  have hBmean := integral_boundaryEnergy_le es B
  have hfactor := boundaryFactor_nonneg es
  have hAg := frobenius_sq_le_one_of_density A hA htraceA
  have hBg := frobenius_sq_le_one_of_density B hB htraceB
  have hintA := (integrable_boundaryEnergy es A).const_mul (2 : ℝ)
  have hintB := (integrable_boundaryEnergy es B).const_mul (2 : ℝ)
  calc
    _ ≤ ∫ U, (2 * boundaryEnergy es A U + 2 * boundaryEnergy es B U) ∂(boundaryHaar es) :=
      integral_mono (integrable_boundaryEnergy es (A - B)) (hintA.add hintB) (boundaryEnergy_sub_le es A B)
    _ = (2 * (∫ U, boundaryEnergy es A U ∂(boundaryHaar es)) +
        2 * (∫ U, boundaryEnergy es B U ∂(boundaryHaar es))) := by
      rw [integral_add hintA hintB, integral_const_mul, integral_const_mul]
    _ ≤ 4 * boundaryFactor es := by
      have ha := hAmean.trans (mul_le_of_le_one_right hfactor hAg)
      have hb := hBmean.trans (mul_le_of_le_one_right hfactor hBg)
      linarith

/-- The endpoint Haar factor is below the manuscript's frontier weight, even
when the physical dimension exceeds two. -/
theorem Endpoint.factor_le_cut_weight (e : Endpoint) (p c : ℕ) (hp : 2 ≤ p)
    (hbath : e.bath = p * 5 ^ c) (hprofile : (e.selected, c) ∈ FrontierFive.rootTypes) :
    e.factor ≤ (FrontierFive.weight e.selected c : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 < e.selected := (Finset.mem_filter.mp hprofile).2.1
  calc
    _ = FrontierFive.haarAt p e.selected c := by
      simp [Endpoint.factor, Endpoint.Dim, FrontierFive.haarAt, FrontierFive.bathRows,
        FrontierFive.allRows, hbath]
    _ ≤ FrontierFive.haarAt 2 e.selected c := (FrontierFive.charges_decrease (by norm_num) hp' hs c).1
    _ = (FrontierFive.haar e.selected c : ℝ) := (FrontierFive.charges_at_two e.selected c).1
    _ ≤ _ := by exact_mod_cast FrontierFive.initial_weight (e.selected, c) hprofile

theorem boundaryFactor_le_cut_weights (es : List Endpoint) (p : ℕ) (hp : 2 ≤ p) (traced : Endpoint → ℕ)
    (hshape : ∀ e ∈ es, e.bath = p * 5 ^ traced e ∧ (e.selected, traced e) ∈ FrontierFive.rootTypes) :
    boundaryFactor es ≤ (es.map fun e ↦ (FrontierFive.weight e.selected (traced e) : ℝ)).prod := by
  induction es with
  | nil => simp [boundaryFactor]
  | cons e es ih =>
    have hh := hshape e (List.mem_cons_self)
    have hle := e.factor_le_cut_weight p (traced e) hp hh.1 hh.2
    have htail := ih (fun v hv ↦ hshape v (List.mem_cons_of_mem _ hv))
    change e.factor * boundaryFactor es ≤ (FrontierFive.weight e.selected (traced e) : ℝ) * _
    calc
      _ ≤ (FrontierFive.weight e.selected (traced e) : ℝ) * boundaryFactor es :=
        mul_le_mul_of_nonneg_right hle (boundaryFactor_nonneg es)
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (e.factor_nonneg.trans hle)

/-- The initial Haar envelope `4 W(H,Q)` for normalized augmented states.
The list runs over endpoints with at least one selected leg, so the omitted
sites have frontier weight one. -/
theorem integral_boundaryEnergy_density_sub_le_cut_weights (es : List Endpoint) (p : ℕ) (hp : 2 ≤ p)
    (traced : Endpoint → ℕ)
    (hshape : ∀ e ∈ es, e.bath = p * 5 ^ traced e ∧ (e.selected, traced e) ∈ FrontierFive.rootTypes)
    (A B : BoundaryMatrix es) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htraceA : A.trace = 1) (htraceB : B.trace = 1) :
    (∫ U, boundaryEnergy es (A - B) U ∂(boundaryHaar es)) ≤
      4 * (es.map fun e ↦ (FrontierFive.weight e.selected (traced e) : ℝ)).prod :=
  (integral_boundaryEnergy_density_sub_le es A B hA hB htraceA htraceB).trans
    (mul_le_mul_of_nonneg_left (boundaryFactor_le_cut_weights es p hp traced hshape) (by norm_num))

end

end PEPSProofs.FrontierHaar
