import PEPSProofs.CheckerboardCurveReference
import PEPSProofs.CheckerboardCurveSlices
import PEPSProofs.CheckerboardWardScalar

/-! Read the two endpoints of the interpolation using one common
Gaussian row block. With no spectators, the right probe is the identity. -/

open Matrix MeasureTheory QICLean.ComplexGaussian Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (numberedObservable)
open CheckerboardStar (spectators)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

omit [Fintype V] [DecidableRel G.Adj] in
theorem cbCurve_empty (hs : spectators c x = ∅) : IsEmpty (c.OtherSelectedEdge x) := by
  have he (e : V × V) (h : e ∈ c.selected) : e.1 = x := by
    by_contra hn
    have hm : e.1 ∈ spectators c x := mem_erase.mpr ⟨hn, mem_image_of_mem _ h⟩
    simp [hs] at hm
  refine ⟨fun e ↦ e.1.2 ?_⟩
  rcases e.2 with h | h
  · exact Or.inl (he _ h)
  · exact Or.inr (he _ h)

open scoped Classical in
open FrontierTracelessBasis in
theorem cbCurve_bessel (hs : spectators c x = ∅) (ht : (c.profile x).2 = 0)
    (M : Matrix (Fin (cbWardRows c x)) (Fin (cbWardRows c x)) ℂ) :
    ∑ q : c.ContactCoordinate x 6, Complex.normSq (M * cbWardMatrixRow c x q).trace ≤ ‖M‖ ^ 2 := by
  classical
  have hh (q : c.ContactCoordinate x 6) : (cbWardMatrixRow c x q)ᴴ = cbWardMatrixRow c x q :=
    (FrontierHaar.bathLift_isHermitian _ (numberedObservable_hermitian q.1)).eq
  have hv : Orthonormal ℂ (fun q : c.ContactCoordinate x 6 ↦ flatten (cbWardMatrixRow c x q)) := by
    have := cbCurve_empty c x hs
    rw [orthonormal_iff_ite]
    intro i j
    have he : i.1 = j.1 ↔ i = j :=
      ⟨fun h ↦ Prod.ext h (Subsingleton.elim _ _), fun h ↦ congrArg Prod.fst h⟩
    rw [flatten_inner, hh]
    unfold cbWardMatrixRow FrontierHaar.bathLift
    rw [Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
      Matrix.trace_one, Fintype.card_fin]
    simp only [numberedObservable, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv,
      productObservable_pair_trace, he, ht, pow_zero, Nat.cast_one, one_mul]
  have hb := hv.sum_inner_products_le (s := Finset.univ) (flatten M)
  rw [flatten_norm_sq] at hb
  refine le_trans ?_ hb
  refine sum_le_sum fun q _ ↦ le_of_eq ?_
  rw [Complex.normSq_eq_norm_sq, flatten_inner, hh, Matrix.trace_mul_comm]

def cbCurveOutputAt {d p : ℕ} (hm : x ∈ H) (h : H → Fin p) (z : gaussianGraphSamples G d p) :=
  deletionRowOutput (cbWardActive c x hx H U h z)ᵀ
    (checkerboardSliceSample c x hx (h ⟨x, hm⟩) (z x))

theorem cbCurve_endpoint_trace {d p : ℕ} [NeZero d] (hm : x ∈ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G d p) :
    (checkerboardInserted c x hx (bornDefectRows (gaussianGraphRows z) H h) U).trace =
      ((cbWardRows c x d : ℝ) : ℂ) * (cbCurveOutputAt c x hx H U hm h z).trace := by
  have hd := NeZero.pos d
  let A := bornDefectRows (gaussianGraphRows z) H h
  let K := (c.fullDeletion x).cutState A U
  let X := checkerboardInsertion c x hx (activeGram A x)
  let e := ((c.rootSelectedNumberingAt x hx d).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin d))).trans (c.splitSelectedFrontier x).symm
  have he : (X K).submatrix e e = _ := checkerboardInsertion_eq_sliceSample c x hx H U h hm hu z K
  change (X K).trace = _
  rw [← Matrix.trace_submatrix_equiv e, he, Matrix.trace_smul, Complex.real_smul,
    checkerboardBath_trace_eq_rowOutput (by positivity)]
  simp only [cbCurveOutputAt, cbWardActive, cbWardInput, checkerboardRootInputCoefficient,
    Matrix.transpose_transpose]
  rfl

theorem cbCurve_endpoint_pair {d p : ℕ} [NeZero d] (hs : spectators c x = ∅) (hm : x ∈ H) (hu : x ∈ U)
    (h : H → Fin p) (z : gaussianGraphSamples G d p) (q : c.ContactCoordinate x d) :
    checkerboardCoordinate c (c.contactCoordinateEquiv x hx q)
        (checkerboardInserted c x hx (bornDefectRows (gaussianGraphRows z) H h) U) =
      ((cbWardRows c x d : ℝ) : ℂ) * (cbCurveOutputAt c x hx H U hm h z * cbWardMatrixRow c x q).trace := by
  classical
  have hd := NeZero.pos d
  let A := bornDefectRows (gaussianGraphRows z) H h
  let K := (c.fullDeletion x).cutState A U
  let X := checkerboardInsertion c x hx (activeGram A x)
  let e := ((c.rootSelectedNumberingAt x hx d).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin d))).trans (c.splitSelectedFrontier x).symm
  have he : (X K).submatrix e e = _ := checkerboardInsertion_eq_sliceSample c x hx H U h hm hu z K
  have hi : indexedObservable q.2 = 1 := by
    have := cbCurve_empty c x hs
    ext i j
    simp [indexedObservable, Matrix.one_apply, Subsingleton.elim i j]
  change checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) (X K) = _
  rw [checkerboardCoordinate_eq_rectangular c x hx q (X K)]
  change (((X K).submatrix e e) * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace = _
  rw [he, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    checkerboardBath_pairing_eq_rowOutput (by positivity), hi, FrontierParseval.readRight_one]
  simp only [cbCurveOutputAt, cbWardActive, cbWardInput, checkerboardRootInputCoefficient,
    Matrix.transpose_transpose]
  rfl

theorem cbCurve_numerator {p : ℕ} (hs : spectators c x = ∅) (ht : (c.profile x).2 = 0)
    (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    let A := bornDefectRows (gaussianGraphRows z) H h
    let X := checkerboardInsertion c x hx (activeGram A x)
    let Z := checkerboardInserted c x hx A B
    let δ := X ((c.fullDeletion x).cutState A U - (c.fullDeletion x).cutState A B)
    let P := cbCurveOutputAt c x hx H U hm h z
    let Q := cbCurveOutputAt c x hx H B hm h z
    (∑ j, Complex.normSq (Z.trace * checkerboardCoordinate c j δ -
      δ.trace * checkerboardCoordinate c j Z)) ≤
        (cbWardRows c x : ℝ) ^ 4 * ‖Q.trace • P - P.trace • Q‖ ^ 2 := by
  classical
  intro A X Z δ P Q
  let M := Q.trace • P - P.trace • Q
  have he : δ = checkerboardInserted c x hx A U - Z := map_sub X _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cbCurve_bessel c x hs ht M) (by positivity))
  rw [← (c.contactCoordinateEquiv (D := 6) x hx).sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ le_of_eq ?_
  have hw : Z.trace * checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) δ -
      δ.trace * checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) Z =
      ((cbWardRows c x : ℝ) : ℂ) ^ 2 * (M * cbWardMatrixRow c x q).trace := by
    rw [he, map_sub, Matrix.trace_sub]
    unfold Z A M P Q
    rw [cbCurve_endpoint_trace c x hx H U hm hu, cbCurve_endpoint_trace c x hx H B hm hb,
      cbCurve_endpoint_pair c x hx H U hs hm hu, cbCurve_endpoint_pair c x hx H B hs hm hb,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hw, Complex.normSq_mul, map_pow, Complex.normSq_ofReal]
  ring

theorem cbCurve_outputs_affine {I : Type*} [Fintype I] {k : ℕ}
    (A B : Matrix I I ℂ) (s : ℝ) (g : Sample (Fin k × I)) :
    let P := deletionRowOutput Aᵀ g
    let Q := deletionRowOutput Bᵀ g
    let X := deletionRowOutput (s • A + (1 - s) • B)ᵀ g
    let Y := deletionRowOutput (A - B)ᵀ g
    X.trace • Y - Y.trace • X = Q.trace • P - P.trace • Q ∧
      X.trace.re = s * P.trace.re + (1 - s) * Q.trace.re := by
  intro P Q X Y
  have ha : deletionRowOutput (s • A + (1 - s) • B)ᵀ g = s • P + (1 - s) • Q := by
    simp only [P, Q, deletionRowOutput, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [smul_comm _ s, smul_comm _ (1 - s)]
  have hb : deletionRowOutput (A - B)ᵀ g = P - Q := by
    simp only [P, Q, deletionRowOutput, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  have hc : (s • P + (1 - s) • Q).trace • (P - Q) -
      (P - Q).trace • (s • P + (1 - s) • Q) = Q.trace • P - P.trace • Q := by
    ext i j
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  unfold X Y
  rw [ha, hb, hc]
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, and_self]

theorem cbCurve_rows_affine {I : Type*} [Fintype I] {k : ℕ}
    (A B : Matrix I I ℂ) (s : ℝ) (g : Sample (Fin k × I)) :
    let P := deletionRowOutput Aᵀ g
    let Q := deletionRowOutput Bᵀ g
    cbCurveRows (s • A + (1 - s) • B)ᵀ (A - B)ᵀ g =
      ‖Q.trace • P - P.trace • Q‖ ^ 2 / (s * P.trace.re + (1 - s) * Q.trace.re) ^ 3 := by
  intro P Q
  obtain ⟨h₁, h₂⟩ := cbCurve_outputs_affine A B s g
  rw [cbCurveRows, cbCurveHessian, h₁, h₂]

theorem cbCurve_cancel {k : ℕ} (hk : (k : ℝ) ≠ 0) (w r a b s q : ℝ) :
    w / (r * (s * (k * a) + (1 - s) * (k * b)) ^ 3) * ((k : ℝ) ^ 4 * q) =
      w * (q / (s * a + (1 - s) * b) ^ 3) / (r / k) := by
  rw [show s * (k * a) + (1 - s) * (k * b) = k * (s * a + (1 - s) * b) by ring,
    mul_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, mul_inv, mul_inv, inv_inv]
  field_simp

theorem cbCurve_half_rows {p : ℕ} (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    0 ≤ cbCurveHalf c x hx H U B s h z ∧
    cbCurveHalf c x hx H U B s h z ≤
      bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
        cbCurveRows (cbCurvePath c x hx H U B s h z)ᵀ
          (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z)ᵀ
          (checkerboardSliceSample c x hx (h ⟨x, hm⟩) (z x)) /
        (cbWardReference c x hx U z / cbWardRows c x) := by
  have hk : cbWardRows c x = 6 := by simp [cbWardRows, ho, ht]
  have hr (W : Finset V) (hw : x ∈ W) : 0 ≤ cbWardTrace c x hx H W h z :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx _ W hw).trace_nonneg).1
  have hf : 0 ≤ cbWardReference c x hx U z :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx _ U hu).trace_nonneg).1
  have ht' (W : Finset V) (hw : x ∈ W) : cbWardTrace c x hx H W h z =
      (cbWardRows c x : ℝ) * (cbCurveOutputAt c x hx H W hm h z).trace.re := by
    rw [cbWardTrace, cbCurve_endpoint_trace c x hx H W hm hw, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hw := div_nonneg (bornTiltWeight_nonneg (gaussianGraphRows z) H
    (U \ (c.fullDeletion x).removed) h)
    (mul_nonneg hf (pow_nonneg (add_nonneg (mul_nonneg hi.1 (hr U hu))
      (mul_nonneg (sub_nonneg.mpr hi.2) (hr B hb))) 3))
  refine ⟨mul_nonneg hw (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _), ?_⟩
  refine (mul_le_mul_of_nonneg_left (cbCurve_numerator c x hx H U B hs ht hm hu hb h z) hw).trans_eq ?_
  rw [ht' U hu, ht' B hb, cbCurve_cancel (by simp [hk] : (cbWardRows c x : ℝ) ≠ 0), cbCurvePath, cbCurve_rows_affine]
  rfl

end PEPSProofs.ReadoutBorn
