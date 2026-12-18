import PEPSProofs.CheckerboardWardMixing
import PEPSProofs.CheckerboardInputEnergy
import PEPSProofs.CheckerboardSquareIntegrability
import PEPSProofs.FrontierHaarBoundary

/-! The positive physical blocks in fd:eq:checker6jointgram, on the actual
deleted graph. Their six repeated rows determine the joint purity. -/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {I : Type*} [Fintype I] {r : ℕ}

def cbWardBlockPurity (s : Fin r) (T U : Matrix I I ℂ) (θ : ℝ) : ℝ :=
  (∑ u, ‖checkerboardRootRayBlocks s T U T θ (1 - θ) 0 u‖ ^ 2) / 6

/-- Exactly the eigenvalue sum of squares with the row normalization
of checkerboardRootRay_diagonalize. -/
theorem cbWard_spectral_purity [DecidableEq I] (s : Fin r) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let hB := checkerboardRootRayBlocks_posSemidef s T U T hT hU hT hθ.1
      (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
    (∑ q : Fin 6 × (I × Fin r), ((6 : ℝ)⁻¹ *
      (hB q.2.2).isHermitian.eigenvalues q.2.1) ^ 2) = cbWardBlockPurity s T U θ := by
  intro hB
  let B := checkerboardRootRayBlocks s T U T θ (1 - θ) 0
  have he (u : Fin r) : (∑ i, ((hB u).isHermitian.eigenvalues i) ^ 2) = ‖B u‖ ^ 2 := by
    rw [← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, (hB u).isHermitian.eq,
      ← pow_two, (hB u).isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin 6, ∑ q : I × Fin r, ((6 : ℝ)⁻¹ *
    (hB q.2).isHermitian.eigenvalues q.1) ^ 2) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.sum_prod_type_right]
  simp only [mul_pow, ← Finset.mul_sum, he]
  unfold cbWardBlockPurity B
  ring

/-- Only the selected row carries the active signal. Summing over all rows
keeps the reference coefficient proportional to the inverse row count. -/
theorem cbWard_purity_rows (hr : 2 ≤ r) (s : Fin r) (T U : Matrix I I ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbWardBlockPurity s T U θ ∧
    cbWardBlockPurity s T U θ ≤ cbWardLeft θ * ‖T‖ ^ 2 + cbWardRight θ * ‖U‖ ^ 2 := by
  have ht := hθ.1
  have hu := sub_nonneg.mpr hθ.2
  let b := (1 - θ) * (r : ℝ)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hbr : (r : ℝ) * b = 1 - θ := by
    unfold b
    have hr₀ : 0 < (r : ℝ) := by linarith
    field_simp
  have hd : b ≤ (1 - θ) / 2 := by linarith [mul_le_mul_of_nonneg_right hr' hb]
  have he (u : Fin r) :
      ‖checkerboardRootRayBlocks s T U T θ (1 - θ) 0 u‖ ^ 2 ≤
        (b * ‖U‖) ^ 2 + if u = s then 2 * b * ‖U‖ * θ * ‖T‖ + (θ * ‖T‖) ^ 2 else 0 := by
    by_cases h : u = s
    · simp only [checkerboardRootRayBlocks, ite_eq_left h, zero_smul, add_zero]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (b • U) (θ • T)) 2).trans_eq ?_
      rw [norm_smul_of_nonneg hb, norm_smul_of_nonneg ht]
      ring
    · simp only [checkerboardRootRayBlocks, ite_eq_right h, add_zero]
      exact le_of_eq (congrArg (· ^ 2) (norm_smul_of_nonneg hb U))
  constructor
  · unfold cbWardBlockPurity
    positivity
  apply le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun u _ ↦ he u) (by norm_num : (0 : ℝ) ≤ 6))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)]
  have h₁ := mul_nonneg (mul_nonneg ht hb) (sq_nonneg (‖T‖ - ‖U‖))
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ θ * ‖T‖ ^ 2 + ‖U‖ ^ 2 by positivity)
  unfold cbWardLeft cbWardRight
  linarith only [h₁, h₂, congrArg (· * (b * ‖U‖ ^ 2)) hbr]

theorem cbWard_purity_bound (s : Fin 2) (T U : Matrix I I ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbWardBlockPurity s T U θ ∧
    cbWardBlockPurity s T U θ ≤ cbWardLeft θ * ‖T‖ ^ 2 + cbWardRight θ * ‖U‖ ^ 2 := by
  exact cbWard_purity_rows (by decide) s T U hθ

theorem measurable_cbWardNorm {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Matrix I I ℂ} (hT : Measurable T) :
    Measurable (fun z ↦ ‖T z‖ ^ 2) := by
  simp only [Matrix.frobenius_norm_sq_eq_sum]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (hT.eval_matrix (i := i) (j := j)).norm.pow_const 2

theorem measurable_cbWardBlockPurity {Ω : Type*} [MeasurableSpace Ω] (s : Fin r)
    {T U : Ω → Matrix I I ℂ} (hT : Measurable T) (hU : Measurable U) (θ : ℝ) :
    Measurable (fun z ↦ cbWardBlockPurity s (T z) (U z) θ) := by
  unfold cbWardBlockPurity
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun u _ ↦ ?_
  have hm : Measurable (fun z ↦ checkerboardRootRayBlocks s (T z) (U z) (T z) θ (1 - θ) 0 u) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases hu : u = s
    · simp only [checkerboardRootRayBlocks, ite_eq_left hu, zero_smul, add_zero, Matrix.add_apply,
        Matrix.smul_apply]
      exact ((hU.eval_matrix (i := i) (j := j)).const_smul ((1 - θ) * (r : ℝ)⁻¹)).add
        ((hT.eval_matrix (i := i) (j := j)).const_smul θ)
    · simp only [checkerboardRootRayBlocks, ite_eq_right hu, add_zero, Matrix.smul_apply]
      exact (hU.eval_matrix (i := i) (j := j)).const_smul ((1 - θ) * (r : ℝ)⁻¹)
  exact measurable_cbWardNorm hm

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

def cbWardInput (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :=
  checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState A U)

theorem cbWard_input_range (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    ‖cbWardInput c x hx A U‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  let d := c.fullDeletion x
  by_cases ht : (d.cutGram A U).trace = 0
  · have he : d.cutState A U = 0 := by simp [Cut.cutState, ht]
    have h0 : cbWardInput c x hx A U = 0 := by
      unfold cbWardInput
      rw [he]
      ext i j
      simp [checkerboardRootInputCoefficient, checkerboardChildMarginal, Matrix.partialTraceRight_apply]
    simp [h0]
  exact FrontierHaar.frobenius_sq_le_one_of_density _
    (checkerboardRootInputCoefficient_posSemidef c x hx _ (d.cutState_posSemidef A U))
    (checkerboardRootInputCoefficient_trace c x hx A U ht)

theorem measurable_cbWardInput (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      cbWardInput c x hx (gaussianGraphRows z) U) := by
  have hm := (c.scalarFullDeletion x).measurable_gaussianSelectedState (D := D) (p := p) U
  let e := (c.scalarFullSelectedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
  apply Measurable.of_eval_matrix
  intro i j
  simp only [cbWardInput, checkerboardRootInputCoefficient, checkerboardChildMarginal_cutState,
    c.partialTraceRight_contactInput_eq_scalarFull x hx, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact hm.eval_matrix (i := e.symm j) (j := e.symm i)

def cbWardActive (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  cbWardInput c x hx (bornDefectRows (gaussianGraphRows z) H h) U

def cbWardFull (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V)
    (z : gaussianGraphSamples G D p) := cbWardInput c x hx (gaussianGraphRows z) U

theorem measurable_cbWardActive (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (h : H → Fin p) : Measurable (cbWardActive (D := 6) c x hx H U h) := by
  exact measurable_bornDefect_of_rows (fun A ↦ cbWardInput c x hx A U)
    H h (measurable_cbWardInput c x hx U)

def cbWardTrace (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  (checkerboardInserted c x hx (bornDefectRows (gaussianGraphRows z) H h) U).trace.re

def cbWardReference (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V)
    (z : gaussianGraphSamples G D p) :=
  (checkerboardInserted c x hx (gaussianGraphRows z) U).trace.re

theorem cbWard_trace_positive_rows (hp₁ : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U : Finset V) (hu : x ∈ U) (h : H → Fin p) (D : ℕ := 6) [NeZero D] :
    ∀ᵐ z ∂gaussianGraphLaw G D p, 0 < cbWardTrace c x hx H U h z ∧
      0 < cbWardReference c x hx U z := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp₁,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (by omega : p ≠ 0) H h] with z hz hr
  have hp (A : SiteRows G D p) (ha : 0 < partialContraction A U) :
      0 < (checkerboardInserted c x hx A U).trace.re := by
    rw [checkerboardInserted, activeInsertion_trace_real_ratio c x hx A U hu]
    exact div_pos (positive_cutTrace_of_contraction c A U ha)
      (positive_cutTrace_of_contraction (c.fullDeletion x) A U ha)
  exact ⟨hp _ (hr U), hp _ (hz U)⟩

theorem cbWard_trace_positive (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U : Finset V) (hu : x ∈ U) (h : H → Fin 2) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 2, 0 < cbWardTrace c x hx H U h z ∧
      0 < cbWardReference c x hx U z := by
  exact cbWard_trace_positive_rows (by decide) c x hx H U hu h

def cbWardSquare {J : Type*} [Fintype J] (keep : Bool) (s : CheckerboardSquares J) :=
  if keep then cbMatrix s else cbScalar s

theorem cbWard_square_eq {J : Type*} [Fintype J] (keep : Bool) (s : CheckerboardSquares J) :
    cbWardSquare keep s = s.w * ∑ j, Complex.normSq (if keep then s.m j else s.q j) := by
  cases keep <;> rfl

def cbWardMixedScore (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (keep : Bool) (θ : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :=
  cbWardKernel (cbWardTrace c x hx H U h z) (cbWardReference c x hx U z) θ *
    checkerboardLocalScore 6 c x hx H U B p (cbWardSquare keep) h z

private theorem cbWard_cancel (θ w q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cbWardKernel a b θ * (w / (a * b) * q) =
      w / (θ * a + (1 - θ) * b) ^ 2 * q := by
  unfold cbWardKernel
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel₀ w (mul_pos ha hb).ne']
  ring

/-- Almost surely this is precisely the squared numerator over the
square of the combined trace, with the original child weight. -/
theorem cbWard_mixed_score_eq_rows (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hu : x ∈ U) (keep : Bool) (θ : ℝ) (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 p,
      let A := gaussianGraphRows z
      let s := checkerboardLocalSquares c x hx A H U B h
      let a := cbWardTrace c x hx H U h z
      let b := cbWardReference c x hx U z
      cbWardMixedScore c x hx H U B keep θ h z =
        bornTiltWeight A H (U \ (c.fullDeletion x).removed) h / (θ * a + (1 - θ) * b) ^ 2 *
          ∑ j, Complex.normSq (if keep then s.m j else s.q j) := by
  filter_upwards [cbWard_trace_positive_rows hp c x hx H U hu h] with z hz
  intro A s a b
  unfold cbWardMixedScore checkerboardLocalScore
  rw [cbWard_square_eq]
  exact cbWard_cancel θ (bornTiltWeight A H (U \ (c.fullDeletion x).removed) h)
    (∑ j, Complex.normSq (if keep then s.m j else s.q j)) hz.1 hz.2

theorem cbWard_mixed_score_eq (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hu : x ∈ U) (keep : Bool) (θ : ℝ) (h : H → Fin 2) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 2,
      let A := gaussianGraphRows z
      let s := checkerboardLocalSquares c x hx A H U B h
      let a := cbWardTrace c x hx H U h z
      let b := cbWardReference c x hx U z
      cbWardMixedScore c x hx H U B keep θ h z =
        bornTiltWeight A H (U \ (c.fullDeletion x).removed) h / (θ * a + (1 - θ) * b) ^ 2 *
          ∑ j, Complex.normSq (if keep then s.m j else s.q j) := by
  exact cbWard_mixed_score_eq_rows (by decide) c x hx H U B hu keep θ h

/-- Purity of the actual repeated coefficient in the two denominators. -/
def cbWardJoint (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (hm : x ∈ H) (θ : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :=
  cbWardBlockPurity (h ⟨x, hm⟩) (cbWardActive c x hx H U h z) (cbWardFull c x hx U z) θ

/-- The fixed-angle comparison before integration of the two denominators. -/
def CheckerboardWardAngles (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) (R : ℝ) (p : ℕ := 2) : Prop :=
  let μ := gaussianGraphLaw G 6 p
  let w := checkerboardInputScore (D := 6) (p := p) c x hx H U B keep
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, cbWardMass μ (cbWardMixedScore c x hx H U B keep θ) ≤
    cbWardRow keep * (R * cbWardMass μ (fun h z ↦
      cbWardFactor (cbWardCorrection keep) (cbWardJoint c x hx H U hm θ h z) * w h z))

/-- The two remaining analytic inputs for each of the two squares.
The common exterior weight occurs exactly once, in the input score. -/
def CheckerboardWardEstimates (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) (R : ℝ) : Prop :=
  let μ := gaussianGraphLaw G 6 2
  let w := checkerboardInputScore (D := 6) (p := 2) c x hx H U B keep
  cbWardPurityBounds μ w (fun h z ↦ ‖cbWardActive c x hx H U h z‖ ^ 2) ∧
  cbWardPurityBounds μ w (fun _ z ↦ ‖cbWardFull c x hx U z‖ ^ 2) ∧
  CheckerboardWardAngles c x hx H U B hm keep R

theorem cbWard_input_nonneg (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (keep : Bool) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    0 ≤ checkerboardInputScore c x hx H U B keep h z := by
  apply mul_nonneg (bornTiltWeight_nonneg _ _ _ _)
  unfold checkerboardInputEnergy
  dsimp only
  split
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact sq_nonneg _

theorem cbWard_score_integrable_rows (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (keep : Bool) (h : H → Fin p) :
    let q := checkerboardLocalScore 6 c x hx H U B p (cbWardSquare keep) h
    Integrable q (gaussianGraphLaw G 6 p) ∧ Measurable q := by
  let _ : NeZero p := ⟨by omega⟩
  cases keep
  · exact ⟨checkerboard_scalar_integrable (by decide) hp c x hx hsel H U B h hu hb,
      measurable_cbScalar c x hx H U B h hu hb⟩
  · exact ⟨checkerboard_matrix_integrable (by decide) hp c x hx hsel H U B h hu hb,
      measurable_cbMatrix c x hx H U B h hu hb⟩

theorem cbWard_score_integrable (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (keep : Bool) (h : H → Fin 2) :
    let q := checkerboardLocalScore 6 c x hx H U B 2 (cbWardSquare keep) h
    Integrable q (gaussianGraphLaw G 6 2) ∧ Measurable q := by
  exact cbWard_score_integrable_rows (by decide) c x hx hsel H U B hu hb keep h

set_option maxHeartbeats 1200000 in
/-- The graph version of the hard black estimate. In particular the
normalizing count is shared between the two sides. -/
theorem cbWard_graph_price_rows (hp : 1 < p) {a b : ℝ} (hc : CbWardRates a b)
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (hm : x ∈ H) (keep : Bool) {R : ℝ} (hR : 0 ≤ R)
    (hT : cbWardMomentBounds a b (gaussianGraphLaw G 6 p)
      (checkerboardInputScore c x hx H U B keep) (fun h z ↦ ‖cbWardActive c x hx H U h z‖ ^ 2))
    (hU : cbWardMomentBounds a b (gaussianGraphLaw G 6 p)
      (checkerboardInputScore c x hx H U B keep) (fun _ z ↦ ‖cbWardFull c x hx U z‖ ^ 2))
    (hfixed : CheckerboardWardAngles c x hx H U B hm keep R p) :
    checkerboardLocalMean 6 c x hx H U B p (cbWardSquare keep) ≤
      cbWardPrice keep * (R * checkerboardInputMean 6 c x hx H U B p keep) := by
  let _ : NeZero p := ⟨by omega⟩
  let a := cbWardTrace (D := 6) (p := p) c x hx H U
  let b := fun _ : H → Fin p ↦ cbWardReference (D := 6) (p := p) c x hx U
  let q := checkerboardLocalScore 6 c x hx H U B p (cbWardSquare keep)
  let μ := gaussianGraphLaw G 6 p
  let w := checkerboardInputScore (D := 6) (p := p) c x hx H U B keep
  have ha (j) : Measurable (a j) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := 6) c x hx H U j hu))
  have hb' (j) : Measurable (b j) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_checkerboardInserted (D := 6) (p := p) c x hx U hu))
  have hq := cbWard_score_integrable_rows hp c x hx hsel H U B hu hb keep
  have hF : Measurable (cbWardFull (D := 6) (p := p) c x hx U) := measurable_cbWardInput c x hx U
  have hA := measurable_cbWardActive (p := p) c x hx H U
  have hraw : cbWardMass μ q ≤ cbWardPrice keep * (R * cbWardMass μ w) := by
    refine cbWard_protected keep (p := cbWardJoint (p := p) c x hx H U hm) hR
      (fun j ↦ (hq j).1) (fun j ↦ (hq j).2) ha hb'
      (fun j ↦ cbWard_trace_positive_rows hp c x hx H U hu j)
      (fun j ↦ (checkerboard_input_weighted (D := 6) hp c x hx H U B keep j).1)
      (cbWard_input_nonneg c x hx H U B keep)
      (fun j ↦ measurable_cbWardNorm (hA j)) (fun _ ↦ measurable_cbWardNorm hF)
      (fun j ↦ ae_of_all _ fun z ↦ cbWard_input_range c x hx
        (bornDefectRows (gaussianGraphRows z) H j) U)
      (fun _ ↦ ae_of_all _ fun z ↦ cbWard_input_range c x hx (gaussianGraphRows z) U)
      (fun θ j ↦ measurable_cbWardBlockPurity (j ⟨x, hm⟩) (hA j) hF θ)
      (fun θ hθ j z ↦ cbWard_purity_rows hp (j ⟨x, hm⟩) (cbWardActive c x hx H U j z)
        (cbWardFull c x hx U z) hθ) hc hT hU hfixed
  unfold checkerboardLocalMean checkerboardInputMean
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hraw (by positivity)

theorem cbWard_graph_price (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (hm : x ∈ H) (keep : Bool) {R : ℝ} (hR : 0 ≤ R)
    (h : CheckerboardWardEstimates c x hx H U B hm keep R) :
    checkerboardLocalMean 6 c x hx H U B 2 (cbWardSquare keep) ≤
      cbWardPrice keep * (R * checkerboardInputMean 6 c x hx H U B 2 keep) := by
  exact cbWard_graph_price_rows (by decide : 1 < 2) cbWard_qubit_rates c x hx hsel H U B
    hu hb hm keep hR h.1 h.2.1 h.2.2

end PEPSProofs.ReadoutBorn
