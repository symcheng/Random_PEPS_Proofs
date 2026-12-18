import PEPSProofs.CheckerboardInputEnergy
import PEPSProofs.CheckerboardSignedCavityBridge
import Mathlib.Algebra.QuadraticDiscriminant

/-! The two squares and the signed term of fd:eq:checker6delete.
The coordinates share one draw, both denominators and a common history. -/

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierTracelessBasis (Direction)

structure CheckerboardSquares (I : Type*) where
  w : ℝ
  m : I → ℂ
  q : I → ℂ

variable {I : Type*} [Fintype I]

def cbMatrix (s : CheckerboardSquares I) := s.w * ∑ j, Complex.normSq (s.m j)

def cbScalar (s : CheckerboardSquares I) := s.w * ∑ j, Complex.normSq (s.q j)

def cbCross (s : CheckerboardSquares I) := s.w * ∑ j, (s.q j * conj (s.m j)).re

def cbTotal (s : CheckerboardSquares I) := s.w * ∑ j, Complex.normSq (s.m j - s.q j)

theorem checkerboard_real_pair (a b : ℂ) (t : ℝ) :
    Complex.normSq ((t : ℂ) * a - b) =
      Complex.normSq a * (t * t) - 2 * (b * conj a).re * t + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem checkerboard_square_pencil (s : CheckerboardSquares I) (t : ℝ) :
    s.w * (∑ j, Complex.normSq ((t : ℂ) * s.m j - s.q j)) =
      cbMatrix s * (t * t) - 2 * cbCross s * t + cbScalar s := by
  simp only [checkerboard_real_pair, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, cbMatrix, cbScalar, cbCross]
  ring

theorem checkerboard_total_split (s : CheckerboardSquares I) :
    cbTotal s = cbMatrix s - 2 * cbCross s + cbScalar s := by
  simpa only [cbTotal, Complex.ofReal_one, one_mul, mul_one] using checkerboard_square_pencil s 1

theorem checkerboard_pencil_nonneg (s : CheckerboardSquares I) (hw : 0 ≤ s.w) (t : ℝ) :
    0 ≤ cbMatrix s * (t * t) - 2 * cbCross s * t + cbScalar s := by
  rw [← checkerboard_square_pencil]
  exact mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

set_option maxHeartbeats 1600000 in
theorem checkerboard_active_insertion_psd (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hu : x ∈ U) :
    (checkerboardInsertion c x hx (activeGram A x) ((c.fullDeletion x).cutState A U)).PosSemidef := by
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  let d := c.fullDeletion x
  have hd : d.removed = insert x c.removed := rfl
  have he : activeGram A x = activityOperators A U x := by simp [activityOperators, hu]
  have h : (c.glueKernel d x hx hd (activityOperators A U x) (d.cutState A U)).PosSemidef := by
    rw [Cut.cutState, c.glueKernel_smul d x hx hd, ← c.cutGram_glue d x hx hd A U]
    exact (c.cutGram_posSemidef A U).smul (inv_nonneg.mpr (d.cutGram_posSemidef A U).trace_nonneg)
  rw [he]
  exact (h.submatrix (c.splitBoundary (D := D)).symm).partialTraceRight

/-- Matrix contribution and scalar correction in the actual deletion
identity. The exterior weight belongs to the child, including when x
is a measured endpoint. -/
def checkerboardLocalSquares (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (H U B : Finset V) (h : H → Fin p) :
    CheckerboardSquares (c.SelectedEdge → Direction D) :=
  let d := c.fullDeletion x
  let R := bornDefectRows A H h
  let X := checkerboardInsertion c x hx (activeGram R x)
  let T := d.cutState R U
  let T' := d.cutState R B
  let Z' := X T'
  let z₀ := (checkerboardInsertion c x hx (activeGram A x) (d.cutState A U)).trace.re
  let δ := X (T - T')
  ⟨bornTiltWeight A H (U \ d.removed) h / ((X T).trace.re * z₀),
    fun j ↦ checkerboardCoordinate c j δ,
    fun j ↦ δ.trace * checkerboardCoordinate c j (Z'.trace⁻¹ • Z')⟩

theorem checkerboard_squares_weight (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) :
    0 ≤ (checkerboardLocalSquares c x hx A H U B h).w := by
  have ht (R : SiteRows G D p) :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx R U hu).trace_nonneg).1
  exact div_nonneg (bornTiltWeight_nonneg _ _ _ _) (mul_nonneg (ht _) (ht _))

theorem checkerboard_cross_coordinate (w v : ℝ) (z d m b : ℂ) (hz : 0 ≤ z) :
    w / v * ((d * (z⁻¹ * b)) * conj m).re =
      w * ((d * conj m * b).re / (v * z.re)) := by
  have he : (z.re : ℂ) = z :=
    Complex.ext rfl ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp hz).2)
  have h : (d * (z⁻¹ * b)) * conj m = ((z.re⁻¹ : ℝ) : ℂ) * (d * conj m * b) := by
    rw [Complex.ofReal_inv, he]
    ring
  rw [h, Complex.re_ofReal_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- The cross term is the same signed cubic as in the measured and
ordinary root Haar calculations. This equality also covers zero traces. -/
theorem checkerboard_cross_graph (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U B : Finset V) (h : H → Fin p) (hb : x ∈ B) :
    let d := c.fullDeletion x
    let R := bornDefectRows A H h
    let X := checkerboardInsertion c x hx (activeGram R x)
    let X₀ := checkerboardInsertion c x hx (activeGram A x)
    cbCross (checkerboardLocalSquares c x hx A H U B h) =
      bornTiltWeight A H (U \ d.removed) h * ∑ j,
        checkerboardGraphSignedTerm c x X X₀ (d.cutState R U) (d.cutState R B) (d.cutState A U) j := by
  intro d R X X₀
  rw [cbCross, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [checkerboardLocalSquares, checkerboardGraphSignedTerm]
  rw [map_smul, smul_eq_mul]
  exact checkerboard_cross_coordinate _ _ _ _ _ _
    (checkerboard_active_insertion_psd c x hx R B hb).trace_nonneg

def checkerboardLocalScore (D : ℕ) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ) (f : CheckerboardSquares (c.SelectedEdge → Direction D) → ℝ)
    (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  f (checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h)

def checkerboardLocalMean (D : ℕ) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ) (f : CheckerboardSquares (c.SelectedEdge → Direction D) → ℝ) :=
  (∑ h : H → Fin p, ∫ z, checkerboardLocalScore D c x hx H U B p f h z ∂gaussianGraphLaw G D p) /
    (p : ℝ) ^ H.card

variable [NeZero D] [NeZero p]

theorem checkerboard_local_total (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p) :
    let μ := gaussianGraphLaw G D p
    let f := checkerboardLocalScore D c x hx H U B p cbTotal h
    Integrable f μ ∧ ∀ᵐ z ∂μ, f z = bornTiltWeight (gaussianGraphRows z) H (U \ c.removed) h *
      c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U := by
  intro μ f
  suffices he : ∀ᵐ z ∂μ, f z = bornTiltWeight (gaussianGraphRows z) H (U \ c.removed) h *
      c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U from
    ⟨(checkerboard_tilted_observed_integrable (NeZero.ne D) hp c H h B U).congr
      (he.mono fun _ hz ↦ hz.symm), he⟩
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hz hr
  let d := c.fullDeletion x
  have ht (C : SiteRows G D p) (W : Finset V) (hc : 0 < partialContraction C W) (a : Cut G) :=
    Cut.cutGram_trace_ne_zero_of_partialContraction_pos C W hc a
  exact (checkerboard_signedDeletion c x hx (NeZero.ne D) (gaussianGraphRows z) H U B h hu hb
    (ht _ _ (hr U) c) (ht _ _ (hr B) c) (ht _ _ (hz U) c)
    (ht _ _ (hr U) d) (ht _ _ (hr B) d) (ht _ _ (hz U) d)).symm

theorem checkerboard_local_mean_total (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B) :
    checkerboardLocalMean D c x hx H U B p cbTotal = checkerboardCutMean D c H U B p := by
  apply congrArg (· / (p : ℝ) ^ H.card)
  exact Finset.sum_congr rfl fun h _ ↦
    integral_congr_ae (checkerboard_local_total (D := D) hp c x hx H U B hu hb h).2

end PEPSProofs.ReadoutBorn
