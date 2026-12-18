import PEPSProofs.CheckerboardCurveAveraging
import PEPSProofs.CheckerboardCurveRoot

/-! Both endpoints at a root with no spectator. The number of retained rows and the normalization of the trace are distinct. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (numberedObservable Direction)
open CheckerboardStar (spectators)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

def cbCurveRootEndpoint {d p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G d p) (a : ℕ)
    (g : Sample (Fin (a * d ^ (c.profile x).1) × cbWardFresh c x d)) : Prop :=
  let X := checkerboardInserted c x hx (bornDefectRows (gaussianGraphRows z) H h) U
  let P := deletionRowOutput (cbWardActive c x hx H U h z)ᵀ g
  X.trace = ((cbWardRows c x d : ℝ) : ℂ) * P.trace ∧
    ∀ q : c.ContactCoordinate x d,
      checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) X =
        ((cbWardRows c x d : ℝ) : ℂ) *
          (P * FrontierHaar.bathLift a (numberedObservable q.1)).trace

theorem cbCurve_slice_endpoint {d p : ℕ} [NeZero d] (hs : spectators c x = ∅) (hm : x ∈ H) (hu : x ∈ U)
    (h : H → Fin p) (z : gaussianGraphSamples G d p) :
    cbCurveRootEndpoint c x hx H U h z (d ^ (c.profile x).2)
      (checkerboardSliceSample c x hx (h ⟨x, hm⟩) (z x)) := by
  exact ⟨cbCurve_endpoint_trace c x hx H U hm hu h z, cbCurve_endpoint_pair c x hx H U hs hm hu h z⟩

theorem cbCurve_full_endpoint {d p : ℕ} [NeZero d] [NeZero p] (hs : spectators c x = ∅) (hm : x ∉ H) (hu : x ∈ U)
    (h : H → Fin p) (z : gaussianGraphSamples G d p) :
    cbCurveRootEndpoint c x hx H U h z (p * d ^ (c.profile x).2)
      (checkerboardFullSample c x hx (z x)) := by
  classical
  have hp := NeZero.pos p
  have hd := NeZero.pos d
  let A := bornDefectRows (gaussianGraphRows z) H h
  let K := (c.fullDeletion x).cutState A U
  let X := checkerboardInsertion c x hx (activeGram (gaussianGraphRows z) x)
  let e := ((c.rootSelectedNumberingAt x hx d).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin d))).trans (c.splitSelectedFrontier x).symm
  have he : (X K).submatrix e e = _ := checkerboardInsertion_eq_fullSample c x hx U hu z K
  have hr : checkerboardInserted c x hx A U = X K := by
    unfold checkerboardInserted A
    rw [checkerboard_unmeasuredRoot_gram _ H h x hm]
  unfold cbCurveRootEndpoint
  dsimp only
  rw [hr]
  constructor
  · rw [← Matrix.trace_submatrix_equiv e, he, Matrix.trace_smul, Complex.real_smul,
      checkerboardBath_trace_eq_rowOutput (by positivity)]
    simp only [cbWardActive, cbWardInput, checkerboardRootInputCoefficient, Matrix.transpose_transpose]
    rfl
  intro q
  have hi : indexedObservable q.2 = 1 := by
    have := cbCurve_empty c x hs
    ext i j
    simp [indexedObservable, Matrix.one_apply, Subsingleton.elim i j]
  rw [checkerboardCoordinate_eq_rectangular c x hx q (X K)]
  change (((X K).submatrix e e) * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace = _
  rw [he, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    checkerboardBath_pairing_eq_rowOutput (by positivity), hi, FrontierParseval.readRight_one]
  simp only [cbWardActive, cbWardInput, checkerboardRootInputCoefficient, Matrix.transpose_transpose]
  rfl

open scoped Classical in
theorem cbCurve_projection_sum {d : ℕ} (hs : spectators c x = ∅) (a : ℕ)
    (M : Matrix (Fin (a * d ^ (c.profile x).1)) (Fin (a * d ^ (c.profile x).1)) ℂ) :
    (∑ q : c.ContactCoordinate x d,
      Complex.normSq (M * FrontierHaar.bathLift a (numberedObservable q.1)).trace) =
        cbCurveTests a (c.profile x).1 M 1 := by
  classical
  have := cbCurve_empty c x hs
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, cbCurveTests,
    Complex.normSq_eq_norm_sq, checkerboardRootHaarReadout, star_one,
    show (1 : unitaryGroup (Fin (a * d ^ (c.profile x).1)) ℂ).val = 1 from rfl,
    Matrix.one_mul, Matrix.mul_one]

theorem cbCurve_endpoint_energy {d p : ℕ} (hs : spectators c x = ∅)
    (h : H → Fin p) (z : gaussianGraphSamples G d p) {a : ℕ}
    {g : Sample (Fin (a * d ^ (c.profile x).1) × cbWardFresh c x d)}
    (hu : cbCurveRootEndpoint c x hx H U h z a g) (hb : cbCurveRootEndpoint c x hx H B h z a g) :
    let A := bornDefectRows (gaussianGraphRows z) H h
    let X := checkerboardInsertion c x hx (activeGram A x)
    let Z := checkerboardInserted c x hx A B
    let δ := X ((c.fullDeletion x).cutState A U - (c.fullDeletion x).cutState A B)
    let P := deletionRowOutput (cbWardActive c x hx H U h z)ᵀ g
    let Q := deletionRowOutput (cbWardActive c x hx H B h z)ᵀ g
    (∑ j, Complex.normSq (Z.trace * checkerboardCoordinate c j δ -
      δ.trace * checkerboardCoordinate c j Z)) =
      (cbWardRows c x d : ℝ) ^ 4 * cbCurveTests a (c.profile x).1 (Q.trace • P - P.trace • Q) 1 := by
  classical
  intro A X Z δ P Q
  let M := Q.trace • P - P.trace • Q
  have he : δ = checkerboardInserted c x hx A U - Z := map_sub X _ _
  rw [← cbCurve_projection_sum c x hs, ← (c.contactCoordinateEquiv (D := d) x hx).sum_comp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hw : Z.trace * checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) δ -
      δ.trace * checkerboardCoordinate c (c.contactCoordinateEquiv x hx q) Z =
      ((cbWardRows c x d : ℝ) : ℂ) ^ 2 *
        (M * FrontierHaar.bathLift a (numberedObservable q.1)).trace := by
    rw [he, map_sub, Matrix.trace_sub]
    unfold Z A M P Q
    rw [hu.1, hb.1, hu.2 q, hb.2 q, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hw, Complex.normSq_mul, map_pow, Complex.normSq_ofReal]
  unfold M
  ring

theorem cbCurve_half_score {d p : ℕ} [NeZero d] (hs : spectators c x = ∅) (s : ℝ)
    (h : H → Fin p) (z : gaussianGraphSamples G d p) {a : ℕ}
    {g : Sample (Fin (a * d ^ (c.profile x).1) × cbWardFresh c x d)}
    (hu : cbCurveRootEndpoint c x hx H U h z a g) (hb : cbCurveRootEndpoint c x hx H B h z a g) :
    cbCurveHalf c x hx H U B s h z =
      bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
        cbCurveTestScore a (c.profile x).1 (cbCurvePath c x hx H U B s h z)ᵀ
          (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z)ᵀ g 1 /
        (cbWardReference c x hx U z / cbWardRows c x d) := by
  obtain ⟨he, hr⟩ := cbCurve_outputs_affine
    (cbWardActive c x hx H U h z) (cbWardActive c x hx H B h z) s g
  have hk : (cbWardRows c x d : ℝ) ≠ 0 := by
    have hd := NeZero.pos d
    unfold cbWardRows
    positivity
  unfold cbCurveHalf cbCurveTestScore cbCurvePath
  dsimp only
  have hn := cbCurve_endpoint_energy c x hx H U B hs h z hu hb
  dsimp only [checkerboardInserted] at hn
  rw [hn, cbWardTrace, cbWardTrace, hu.1, hb.1,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, cbCurve_cancel hk, he, hr]

theorem cbCurve_half_nonneg {d p : ℕ} (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) (z : gaussianGraphSamples G d p) :
    0 ≤ cbCurveHalf c x hx H U B s h z := by
  have hr (W : Finset V) (hw : x ∈ W) : 0 ≤ cbWardTrace c x hx H W h z :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx _ W hw).trace_nonneg).1
  have hf : 0 ≤ cbWardReference c x hx U z :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx _ U hu).trace_nonneg).1
  have hw := div_nonneg (bornTiltWeight_nonneg (gaussianGraphRows z) H
    (U \ (c.fullDeletion x).removed) h)
    (mul_nonneg hf (pow_nonneg (add_nonneg (mul_nonneg hi.1 (hr U hu))
      (mul_nonneg (sub_nonneg.mpr hi.2) (hr B hb))) 3))
  exact mul_nonneg hw (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

theorem cbCurve_site_score {d p : ℕ} [NeZero d] (hs : spectators c x = ∅) (s : ℝ)
    (h : H → Fin p) (z : gaussianGraphSamples G d p) (u : gaussianGraphSiteSample G d p x)
    {a : ℕ} {g : Sample (Fin (a * d ^ (c.profile x).1) × cbWardFresh c x d)}
    (hu : cbCurveRootEndpoint c x hx H U h (cbWardReplace x z u) a g)
    (hb : cbCurveRootEndpoint c x hx H B h (cbWardReplace x z u) a g) :
    cbCurveHalf c x hx H U B s h (cbWardReplace x z u) =
      bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
        cbCurveTestScore a (c.profile x).1 (cbCurvePath c x hx H U B s h z)ᵀ
          (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z)ᵀ g 1 /
        (cbWardReference c x hx U (cbWardReplace x z u) / cbWardRows c x d) := by
  have ha (W : Finset V) : cbWardActive c x hx H W h (cbWardReplace x z u) =
      cbWardActive c x hx H W h z :=
    checkerboardRootInputCoefficient_congr_off_root c x hx _ _ W (cbWard_replace_defect x H h z u)
  rw [cbCurve_half_score c x hx H U B hs s h _ hu hb, cbWard_replace_born,
    cbCurvePath, ha U, ha B, cbCurvePath]

end PEPSProofs.ReadoutBorn
