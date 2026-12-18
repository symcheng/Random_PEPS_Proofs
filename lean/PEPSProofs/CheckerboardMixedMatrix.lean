import PEPSProofs.CheckerboardMixedPad
import PEPSProofs.CheckerboardMixedTraces

/-! The matrix square on a resampled site. All spectator coordinates use the same trace denominator. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar
open FrontierTracelessBasis (Direction numberedObservable)

open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

theorem cbMixed_full_coordinate {p : ℕ} [NeZero p] (hm : x ∉ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (q : c.ContactCoordinate x 6) :
    (checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h).m
      (c.contactCoordinateEquiv x hx q) =
      ((cbWardRows c x : ℝ) : ℂ) * (deletionRowOutput (cbWardMatrixInput c x hx H U B h z q)
        (checkerboardFullSample c x hx (z x)) * FrontierHaar.bathLift (p * 6 ^ (c.profile x).2) (numberedObservable q.1)).trace := by
  let d := c.fullDeletion x
  let A := bornDefectRows (gaussianGraphRows z) H h
  let K := d.cutState A U - d.cutState A B
  let X := checkerboardInsertion c x hx (activeGram A x)
  let e := ((c.rootSelectedNumberingAt x hx 6).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin 6))).trans (c.splitSelectedFrontier x).symm
  change checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) (X K) = _
  rw [checkerboardCoordinate_eq_rectangular c x hx q (X K)]
  change (((X K).submatrix e e) * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace = _
  have he := checkerboardInsertion_eq_fullSample c x hx U hu z K
  have hg : activeGram A x = activeGram (gaussianGraphRows z) x :=
    checkerboard_unmeasuredRoot_gram _ H h x hm
  have hp : 0 < p := NeZero.pos _
  unfold X
  rw [hg]
  rw [he, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    checkerboardBath_pairing_eq_rowOutput (by positivity)]
  rfl

open scoped Classical in
theorem cbMixed_full_sum {p : ℕ} [NeZero p] (hm : x ∉ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (a : gaussianGraphSiteSample G 6 p x) :
    (∑ j, Complex.normSq ((checkerboardLocalSquares c x hx
      (gaussianGraphRows (cbWardReplace x z a)) H U B h).m j)) =
    (cbWardRows c x : ℝ) ^ 2 * ∑ q,
      Complex.normSq (deletionRowOutput (cbWardMatrixInput c x hx H U B h z q)
        (checkerboardFullSample c x hx a) * FrontierHaar.bathLift (p * 6 ^ (c.profile x).2) (numberedObservable q.1)).trace := by
  rw [← (c.contactCoordinateEquiv (D := 6) x hx).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cbMixed_full_coordinate c x hx H U B hm hu, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, cbWard_replace_root, cbWardMatrixInput, cbWard_delta_replace]
  rfl

theorem cbMixed_div_sum {J : Type*} [Fintype J] (w d r : ℝ) (hr : r ≠ 0) (y : J → ℂ) :
    w / (r * d) ^ 2 * (r ^ 2 * ∑ j, Complex.normSq (y j)) =
      w * ∑ j, Complex.normSq (y j / (d : ℂ)) := by
  simp only [map_div₀, Complex.normSq_ofReal, ← sum_div, mul_pow, ← pow_two]
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm w, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr), mul_div_assoc]

def CbMixedRowBound {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (g : Ω → Sample (Fin k × I)) (r : Ω → ℝ) (j : ℕ) :=
  ∀ (M : Matrix (Fin k) (Fin k) ℂ), M.trace = 0 → ∀ D : Matrix I I ℂ,
    let f := fun u ↦ cbMixedRowScore M D (g u) (r u)
    Integrable f μ ∧ (∫ u, f u ∂μ) ≤
      (inverseSecond j : ℝ) * (‖M‖ ^ 2 / (k : ℝ) ^ 2) * ‖D‖ ^ 2

theorem cbMixed_row_preserve {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {k : ℕ} {μ : Measure Ω} {g : Ω → Sample (Fin k × I)}
    (hk : 2 < k) (hp : MeasurePreserving g μ (law _)) {T : Matrix I I ℂ}
    (hT : T.PosSemidef) (ht : T.trace = 1) :
    CbMixedRowBound μ g (fun u ↦ gaussianProbeTrace T (g u)) k := by
  intro M hM D
  exact cbCurve_pull_mean hp (f := fun a ↦ cbMixedRowScore M D a (gaussianProbeTrace T a))
    (cbMixed_row_same hk hM D hT ht)

theorem cbMixed_row_reference {p : ℕ} [NeZero p] (hm : x ∈ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (hk : 2 < cbWardRows c x)
    (hF : (cbWardFull c x hx U z).PosSemidef) (hf : (cbWardFull c x hx U z).trace = 1) :
    CbMixedRowBound (gaussianGraphSiteLaw G 6 p x)
      (checkerboardSliceSample c x hx (h ⟨x, hm⟩))
      (fun u ↦ gaussianProbeTrace (cbWardFull c x hx U z) (checkerboardFullSample c x hx u))
      (p * cbWardRows c x) := by
  intro M hM D
  obtain ⟨R, hr, hs, he⟩ := cbCurve_site_blocks c x hx H U hm hu h z
  simp only [cbCurveRead, cbCurve_probe, Matrix.transpose_transpose] at he
  simp only [hs, he]
  exact cbCurve_pull_mean hr (f := fun a ↦ cbMixedRowScore M D
      (closedRowBlock (h ⟨x, hm⟩) a) (closedTracedProbe (cbWardFull c x hx U z) a))
    (cbMixed_row_blocks hk (h ⟨x, hm⟩) hM D hF hf)

def CbMixedMatrixSite {p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G 6 p) (θ C : ℝ) :=
  Integrable (fun u ↦ cbWardMixedScore c x hx H U B true θ h (cbWardReplace x z u))
      (gaussianGraphSiteLaw G 6 p x) ∧
    cbWardRootMean x (cbWardMixedScore c x hx H U B true θ h) z ≤
      C * checkerboardInputScore c x hx H U B true h z

def CbMixedMatrixIdentity {p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G 6 p) (θ : ℝ) :=
  ∀ᵐ u ∂gaussianGraphSiteLaw G 6 p x,
    let y := cbWardReplace x z u
    cbWardMixedScore c x hx H U B true θ h y =
      bornTiltWeight (gaussianGraphRows y) H (U \ (c.fullDeletion x).removed) h /
        cbWardDenom c x hx H U θ h y ^ 2 *
          ∑ j, Complex.normSq ((checkerboardLocalSquares c x hx (gaussianGraphRows y) H U B h).m j)

open scoped Classical in
theorem cbMixed_matrix_site {p : ℕ} (ho : 0 < (c.profile x).1) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) {θ : ℝ} (he : CbMixedMatrixIdentity c x hx H U B h z θ)
    {a j k : ℕ} (ha : cbCurveBath (decide (x ∈ H)) (c.profile x).2 ≤ a)
    (hk : 2 < k) (hj : k ≤ j)
    (g : gaussianGraphSiteSample G 6 p x → Sample (Fin (a * 6 ^ (c.profile x).1) × cbWardFresh c x))
    (r : gaussianGraphSiteSample G 6 p x → ℝ)
    (hd : ∀ u, cbWardDenom c x hx H U θ h (cbWardReplace x z u) = (cbWardRows c x : ℝ) * r u)
    (hs : ∀ u, (∑ i, Complex.normSq ((checkerboardLocalSquares c x hx
      (gaussianGraphRows (cbWardReplace x z u)) H U B h).m i)) =
      (cbWardRows c x : ℝ) ^ 2 * ∑ q, Complex.normSq (deletionRowOutput
        (cbWardMatrixInput c x hx H U B h z q) (g u) *
          FrontierHaar.bathLift a (numberedObservable q.1)).trace)
    (hp : CbMixedRowBound (gaussianGraphSiteLaw G 6 p x) g r j) :
    CbMixedMatrixSite c x hx H U B h z θ
      (cbMixedMatrixFactor (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 * inverseSecond k) := by
  let ν := gaussianGraphSiteLaw G 6 p x
  let w := bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  let D := fun l ↦ readRight (cbWardDelta c x hx H U B h z) (indexedObservable l)
  let M := fun q : c.ContactCoordinate x 6 ↦ FrontierHaar.bathLift a (numberedObservable q.1)
  let f := fun q u ↦ cbMixedRowScore (M q) (D q.2) (g u) (r u)
  have hM (q : c.ContactCoordinate x 6) : (M q).trace = 0 := by
    rw [FrontierHaar.bathLift_trace, FrontierTracelessBasis.numberedObservable_trace ho, mul_zero]
  obtain ⟨hi, hl⟩ := cbMixed_sum_price (μ := ν) ho ha hk hj D f (fun q ↦ hp (M q) (hM q) (D q.2))
  have hw : 0 ≤ w := bornTiltWeight_nonneg _ _ _ _
  have heq : (fun u ↦ cbWardMixedScore c x hx H U B true θ h (cbWardReplace x z u)) =ᵐ[ν]
      (fun u ↦ w * ∑ q, f q u) := by
    filter_upwards [he] with u hu
    dsimp only at hu
    rw [hu, cbWard_replace_born, hd, hs, cbMixed_div_sum _ _ _
      (by unfold cbWardRows; positivity)]
    rfl
  refine ⟨(hi.const_mul w).congr heq.symm, ?_⟩
  unfold cbWardRootMean
  rw [integral_congr_ae heq, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hl hw).trans_eq ?_
  rw [mul_left_comm]
  simp only [checkerboardInputScore, checkerboardInputEnergy, ite_true, D, cbWardDelta, w]

theorem cbMixed_matrix_sites {d : ℕ} (hdim : 1 < d) (ho : 0 < (c.profile x).1) (hu : x ∈ U)
    (h : H → Fin d) (z : gaussianGraphSamples G 6 d)
    (hT : (cbWardActive c x hx H U h z).PosSemidef) (ht : (cbWardActive c x hx H U h z).trace = 1)
    (hF : (cbWardFull c x hx U z).PosSemidef) (hf : (cbWardFull c x hx U z).trace = 1)
    (he : CbMixedMatrixIdentity c x hx H U B h z 1)
    (he' : CbMixedMatrixIdentity c x hx H U B h z 0) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let p := cbMixedMatrixFactor m o t
    CbMixedMatrixSite c x hx H U B h z 1 (p * inverseSecond (rows m o t)) ∧
    CbMixedMatrixSite c x hx H U B h z 0 (p * inverseSecond (rows false o t)) := by
  intro m o t p
  let _ : NeZero d := ⟨by omega⟩
  let T := cbWardActive c x hx H U h z
  let F := cbWardFull c x hx U z
  let g₀ := checkerboardFullSample (D := 6) (p := d) c x hx
  let r₀ := fun u ↦ gaussianProbeTrace F (g₀ u)
  have hd₀ := cbMixed_full_denominator c x hx H U hu h z
  by_cases hm : x ∈ H
  · let g := checkerboardSliceSample (D := 6) c x hx (h ⟨x, hm⟩)
    have ha : 6 ^ t = cbCurveBath m t := by simp [m, hm, cbCurveBath, physicalRows]
    obtain ⟨hh, hr⟩ := cbCurve_row_size m ho t
    rw [← ha] at hh hr
    have hk : 2 < cbWardRows c x := (by decide : 2 < 4).trans hh
    have h0 : rows false o t = 2 * cbWardRows c x := by
      rw [← (cbCurve_row_size false ho t).2]
      exact mul_assoc 2 (6 ^ t) (6 ^ o)
    have hd (u) : cbWardDenom c x hx H U 1 h (cbWardReplace x z u) =
        (cbWardRows c x : ℝ) * gaussianProbeTrace T (g u) := by
      simpa only [cbWardDenom, one_mul, sub_self, zero_mul, add_zero] using
        cbMixed_trace_slice c x hx H U hm hu h z u
    have hs := cbWard_matrix_sum c x hx H U B hm hu h z
    rw [← hr, h0]
    exact ⟨cbMixed_matrix_site c x hx H U B ho h z he ha.ge hk le_rfl g (fun u ↦ gaussianProbeTrace T (g u)) hd hs
      (cbMixed_row_preserve hk (checkerboardSliceSample_measurePreserving c x hx _) hT ht),
      cbMixed_matrix_site c x hx H U B ho h z he' ha.ge (show 2 < 2 * cbWardRows c x by omega)
        (Nat.mul_le_mul_right _ hdim) g r₀ hd₀ hs
        (cbMixed_row_reference c x hx H U hm hu h z hk hF hf)⟩
  have ha : cbCurveBath m t ≤ d * 6 ^ t := by
    rw [show cbCurveBath m t = 2 * 6 ^ t by simp [m, hm, cbCurveBath, physicalRows]]
    exact Nat.mul_le_mul_right _ hdim
  have hlarge : 2 * 6 ^ t * 6 ^ o ≤ d * 6 ^ t * 6 ^ o :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdim)
  obtain ⟨hh, hr⟩ := cbCurve_row_size false ho t
  have hk : 2 < (2 * 6 ^ t) * 6 ^ o := (by decide : 2 < 4).trans hh
  have hd (u) : cbWardDenom c x hx H U 1 h (cbWardReplace x z u) =
      (cbWardRows c x : ℝ) * gaussianProbeTrace T (g₀ u) := by
    simpa only [cbWardDenom, one_mul, sub_self, zero_mul, add_zero] using
      cbMixed_trace_full c x hx H U hm hu h z u
  have hs := cbMixed_full_sum c x hx H U B hm hu h z
  have hp := checkerboardFullSample_measurePreserving (D := 6) (p := d) c x hx
  rw [show m = false from decide_eq_false hm, ← hr]
  exact ⟨cbMixed_matrix_site c x hx H U B ho h z he ha hk hlarge g₀ (fun u ↦ gaussianProbeTrace T (g₀ u)) hd hs
      (cbMixed_row_preserve (hk.trans_le hlarge) hp hT ht),
    cbMixed_matrix_site c x hx H U B ho h z he' ha hk hlarge g₀ r₀ hd₀ hs
      (cbMixed_row_preserve (hk.trans_le hlarge) hp hF hf)⟩

theorem cbMixed_matrix_ae {d : ℕ} (hdim : 1 < d) (ho : 0 < (c.profile x).1) (hu : x ∈ U) (h : H → Fin d) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let p := cbMixedMatrixFactor m o t
    ∀ᵐ z ∂gaussianGraphLaw G 6 d,
      CbMixedMatrixSite c x hx H U B h z 1 (p * inverseSecond (rows m o t)) ∧
      CbMixedMatrixSite c x hx H U B h z 0 (p * inverseSecond (rows false o t)) := by
  intro m o t p
  let _ : NeZero d := ⟨by omega⟩
  have he (θ : ℝ) : ∀ᵐ z ∂gaussianGraphLaw G 6 d, CbMixedMatrixIdentity c x hx H U B h z θ := by
    have hp := (cbWard_replace_preserving G x d).quasiMeasurePreserving.ae
      (cbWard_mixed_score_eq_rows hdim c x hx H U B hu true θ h)
    filter_upwards [Measure.ae_ae_of_ae_prod hp] with z hz
    filter_upwards [hz] with u hq
    simp only [↓reduceIte] at hq
    exact hq
  filter_upwards [cbWard_inputs_ae_rows hdim c x hx H U h, he 1, he 0] with z hz h₁ h₀
  exact cbMixed_matrix_sites c x hx H U B hdim ho hu h z hz.1 hz.2.2.1 hz.2.1 hz.2.2.2 h₁ h₀

theorem cbMixed_matrix_rows {d : ℕ} (hdim : 1 < d) (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    checkerboardLocalMean 6 c x hx H U B d cbMatrix ≤
      checkerboardMatrixRate (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 *
        checkerboardInputMean 6 c x hx H U B d true := by
  let _ : NeZero d := ⟨by omega⟩
  have hs := cbMixed_matrix_ae c x hx H U B hdim (c.selectedEndpoints_profile_pos x hsel) hu
  refine cbMixed_matrix_mean c x hx H U B hdim hsel hu hb hne ?_ ?_
  · intro h
    exact cbMixed_integrate_root c x hx H U B hdim true h _
      (cbWard_matrix_score hdim c x hx hsel H U B hu hb 1 h)
      ((hs h).mono fun _ hz ↦ hz.1)
  intro h
  exact cbMixed_integrate_root c x hx H U B hdim true h _
    (cbWard_matrix_score hdim c x hx hsel H U B hu hb 0 h)
    ((hs h).mono fun _ hz ↦ hz.2)

theorem cbMixed_matrix (hsel : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    checkerboardLocalMean 6 c x hx H U B 2 cbMatrix ≤
      checkerboardMatrixRate (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 *
        checkerboardInputMean 6 c x hx H U B 2 true := by
  exact cbMixed_matrix_rows c x hx H U B (by decide : 1 < 2) hsel hu hb hne

end PEPSProofs.ReadoutBorn
