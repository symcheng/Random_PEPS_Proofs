import PEPSProofs.LowCornerMixed
import PEPSProofs.LowCornerRows
import PEPSProofs.LowCornerSquares

/-! The conditional expectation for each of the two endpoints. The same
inverse moment multiplies the two squares and the signed mixed term. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate Kronecker ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection boundaryHaar
  boundaryRotatedObservable boundaryFactor)
open FrontierTracelessBasis (Direction numberedObservable)

variable {D k : ℕ} (es : List (Endpoint D)) {I : Type*} [Fintype I]

def expense (k : ℕ) (f : ℝ) (A S : Joint es I) :=
  (1 + (excess k : ℝ) * ‖partialTraceRight S‖ ^ 2) *
    charge k f (boundaryFactor es) (energy es A) (frobeniusNormSq (partialTraceRight A))

theorem expense_scale (k : ℕ) (f : ℝ) (A S : Joint es I) :
    expense es k f A S = f * expense es k 1 A S := by
  unfold expense charge
  ring

theorem charge_base_nonneg (hk : 6 ≤ k) (A : Joint es I) :
    0 ≤ charge k 1 (boundaryFactor es) (energy es A) (frobeniusNormSq (partialTraceRight A)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h₁ := row_nonneg hk'
  have h₂ := FrontierHaar.boundaryFactor_nonneg es
  have h₃ := energy_nonneg es A
  unfold charge frobeniusNormSq
  positivity

variable [DecidableEq I] [NeZero k]

def endpoint (A S : Joint es I) (q : Draw es k I) :=
  slope es A S q.1 q.2 (cbCurveRead (partialTraceRight S) q.2) (cbCurveRead (partialTraceRight A) q.2)

theorem endpoint_bound (hk : 6 ≤ k) {A S : Joint es I}
    (ha : A.IsHermitian) (he : (partialTraceRight A).IsHermitian) (he₀ : (partialTraceRight A).trace = 0)
    (hs : S.PosSemidef) (ht : S.trace = 1) (hr : RowBounds k (partialTraceRight S)) :
    Integrable (endpoint es A S) (drawLaw es k I) ∧
    (∫ q, endpoint es A S q ∂drawLaw es k I) ≤ expense es k 1 A S := by
  let ν := law (Fin k × I)
  let σ := partialTraceRight S
  let E := partialTraceRight A
  let z := cbCurveRead (k := k) σ
  let d := cbCurveRead (k := k) E
  let m := ∫ g, (z g ^ 2)⁻¹ ∂ν
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hz : Measurable z := cbSigned_measurable_trace σ
  have hd : Measurable d := cbSigned_measurable_trace E
  have hf := first_average es A hz hr.matrix
  have hc := hr.scalar E he he₀
  have hg := second_average es hs hd z (fun _ ↦ rfl) hc.1 hc.2
  have hi := signed_average es he ha hs.isHermitian hz hf hg
    (mixed_haar_inverse es (MeasurePreserving.id (boundaryHaar es)) (MeasurePreserving.id ν)
      hk σ E A S he he₀ hs ht rfl)
  refine ⟨hi.1, hi.2.trans ?_⟩
  refine (price_charge (k := k) es E A hm).le.trans ?_
  rw [charge_scale hm]
  exact mul_le_mul_of_nonneg_right hr.inverse (charge_base_nonneg es hk A)

omit [NeZero k] [DecidableEq I] [Fintype I] in
theorem marginal_sub (T R : Joint es I) :
    partialTraceRight (T - R) = partialTraceRight T - partialTraceRight R := by
  exact (Matrix.partialTraceRightLM (α := I) (β := BoundaryIndex es)).map_sub T R

omit [NeZero k] in
theorem positive_read (hk : 6 ≤ k) {T : Joint es I} (ht : T.PosSemidef) (h₀ : T.trace = 1) :
    ∀ᵐ q ∂drawLaw es k I, 0 < cbCurveRead (partialTraceRight T) q.2 := by
  exact Measure.quasiMeasurePreserving_snd.ae
    (cbCurve_read_pos (by omega) ht.partialTraceRight (by rw [Matrix.trace_partialTraceRight, h₀]))

theorem centered_ae (hk : 6 ≤ k) {T R : Joint es I}
    (ht : T.PosSemidef) (ht₀ : T.trace = 1) (hr : R.PosSemidef) (hr₀ : R.trace = 1) :
    ∀ᵐ q ∂drawLaw es k I, centered es T R q.1 q.2 ≤
      (endpoint es (T - R) T q + endpoint es (T - R) R q) / 2 := by
  filter_upwards [positive_read es hk ht ht₀, positive_read es hk hr hr₀] with q hz hw
  have he : cbCurveRead (partialTraceRight (T - R)) q.2 =
      cbCurveRead (partialTraceRight T) q.2 - cbCurveRead (partialTraceRight R) q.2 := by
    rw [marginal_sub, cbCurveRead, output_sub, Matrix.trace_sub, Complex.sub_re]
    rfl
  unfold endpoint
  rw [he]
  exact discrepancy_le es T R q.1 q.2 hz hw

theorem centered_bound (hk : 6 ≤ k) {T R : Joint es I}
    (ht : T.PosSemidef) (ht₀ : T.trace = 1) (hr : R.PosSemidef) (hr₀ : R.trace = 1) :
    let μ := drawLaw es k I
    let F (q : Draw es k I) := centered es T R q.1 q.2
    Integrable F μ ∧
      (∫ q, F q ∂μ) ≤ (expense es k 1 (T - R) T + expense es k 1 (T - R) R) / 2 := by
  intro μ F
  have ha := ht.isHermitian.sub hr.isHermitian
  have he : (partialTraceRight (T - R)).IsHermitian := by
    rw [marginal_sub]
    exact ht.partialTraceRight.isHermitian.sub hr.partialTraceRight.isHermitian
  have he₀ : (partialTraceRight (T - R)).trace = 0 := by
    rw [Matrix.trace_partialTraceRight, Matrix.trace_sub, ht₀, hr₀, sub_self]
  have h₁ := endpoint_bound es hk ha he he₀ ht ht₀
    (row_bounds hk _ ht.partialTraceRight (by rw [Matrix.trace_partialTraceRight, ht₀]))
  have h₂ := endpoint_bound es hk ha he he₀ hr hr₀
    (row_bounds hk _ hr.partialTraceRight (by rw [Matrix.trace_partialTraceRight, hr₀]))
  have hsum : Integrable (fun q ↦ endpoint es (T - R) T q + endpoint es (T - R) R q) μ :=
    h₁.1.add h₂.1
  have hm : Measurable F := discrepancy_measurable es measurable_fst measurable_snd T R
    ((cbSigned_measurable_trace _).comp measurable_snd) ((cbSigned_measurable_trace _).comp measurable_snd)
  have hn (q) : 0 ≤ F q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb := centered_ae es hk ht ht₀ hr hr₀
  have hi : Integrable F μ := (hsum.div_const 2).mono' hm.aestronglyMeasurable
    (hb.mono fun q h ↦ by rw [Real.norm_of_nonneg (hn q)]; exact h)
  refine ⟨hi, (integral_mono_ae hi (hsum.div_const 2) hb).trans ?_⟩
  rw [integral_div, integral_add h₁.1 h₂.1]
  exact div_le_div_of_nonneg_right (add_le_add h₁.2 h₂.2) (by norm_num)

theorem reading_price {a o : ℕ} [NeZero D] [NeZero (a * D ^ o)]
    (ho : 0 < o) (hk : 6 ≤ a * D ^ o) {T R : Joint es I}
    (ht : T.PosSemidef) (ht₀ : T.trace = 1) (hr : R.PosSemidef) (hr₀ : R.trace = 1) :
    let n := a * D ^ o
    let f := rowFactor D a o
    (∫ q, reading es a o T R q ∂drawLaw es n I) ≤
      (expense es n f (T - R) T + expense es n f (T - R) R) / 2 := by
  intro n f
  have h₁ := centered_bound es hk ht ht₀ hr hr₀
  have h₂ := reading_bound es ho (by omega : 1 < a * D ^ o) ht.isHermitian hr.isHermitian h₁.1
  have hf : 0 ≤ f := by
    have hn : (1 : ℝ) ≤ ((a * D ^ o : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a * D ^ o)
    exact div_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ hn))
  refine h₂.2.trans ((mul_le_mul_of_nonneg_left h₁.2 hf).trans_eq ?_)
  rw [expense_scale es n f (T - R) T, expense_scale es n f (T - R) R]
  ring

end PEPSProofs.LowCorner
