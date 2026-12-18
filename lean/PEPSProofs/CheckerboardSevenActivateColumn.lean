import PEPSProofs.CheckerboardSevenActivateGram
import PEPSProofs.CheckerboardSevenActivateJensen

/-! The squared norm of a whole column sees a single Gaussian only through its Gram. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS
open PEPSProofs.FrontierFive.Cut
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {K B : Type*} [Fintype K]

theorem column_gram (L : K → B → c.BoundaryEdge → Fin D) (s : ℂ) (b : B)
    (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2) :
    (∑ o, ‖kernel c L s w U z o b‖ ^ 2) =
      ‖s‖ ^ 2 * ∑ k, (c.cutGram (weightedRows (gaussianGraphRows z) w) U (L k b) (L k b)).re := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cutGram, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernel, norm_mul, mul_pow, Matrix.conjTranspose_apply, ← starRingEnd_apply,
    mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem column_insert_mean (v : c.Remaining) (h : V → Option (Fin 2))
    {U : Finset V} (hv : v.val ∉ U) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (z : gaussianGraphSiteSample G D 2 v.val)
    (L : K → B → c.BoundaryEdge → Fin D) (s : ℂ) (b : B) :
    HasMean (gaussianGraphSiteLaw G D 2 v.val)
      (fun x ↦ (∑ o, ‖kernel c L s (effectWeight 0 h) (insert v.val U)
        ((gaussianGraphSplit G D 2 v.val).symm (y,x)) o b‖ ^ 2))
      (∑ o, ‖kernel c L s (effectWeight 0 h) U
        ((gaussianGraphSplit G D 2 v.val).symm (y,z)) o b‖ ^ 2) := by
  let f := fun (x : gaussianGraphSiteSample G D 2 v.val) k ↦
    (c.cutGram (atSplit h y x) (insert v.val U) (L k b) (L k b)).re
  have hm := sum_mean (f := f) (fun k ↦ re_mean (gram_insert_mean v h hv y z (L k b) (L k b)))
  simp only [column_gram]
  exact ⟨hm.1.const_mul _, (integral_const_mul _ _).trans (congrArg (‖s‖ ^ 2 * ·) hm.2)⟩

theorem column_insert_bound (v : c.Remaining) (h : V → Option (Fin 2))
    {U : Finset V} (hv : v.val ∉ U) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (L : K → B → c.BoundaryEdge → Fin D) (s : ℂ) (b : B) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ z, readoutInverseEnergy r (∑ o, ‖kernel c L s (effectWeight 0 h) U
        ((gaussianGraphSplit G D 2 v.val).symm (y,z)) o b‖ ^ 2) ∂gaussianGraphSiteLaw G D 2 v.val) ≤
      ∫⁻ x, readoutInverseEnergy r (∑ o, ‖kernel c L s (effectWeight 0 h) (insert v.val U)
        ((gaussianGraphSplit G D 2 v.val).symm (y,x)) o b‖ ^ 2) ∂gaussianGraphSiteLaw G D 2 v.val := by
  have hm := column_insert_mean v h hv y 0 L s b
  have hj := inverse_mean hm.1 (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hr
  refine le_trans ?_ hj
  have he (z : gaussianGraphSiteSample G D 2 v.val) := (column_insert_mean v h hv y z L s b).2.symm
  simp_rw [he]
  simp

theorem column_insert (v : c.Remaining) (h : V → Option (Fin 2))
    {U : Finset V} (hv : v.val ∉ U) (L : K → B → c.BoundaryEdge → Fin D) (s : ℂ) (b : B)
    {r : ℝ} (hr : 1 ≤ r) :
    columnMoment (gaussianGraphLaw G D 2) (kernel c L s (effectWeight 0 h) U) r b ≤
      columnMoment (gaussianGraphLaw G D 2) (kernel c L s (effectWeight 0 h) (insert v.val U)) r b := by
  have he := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 2) v.val).symm
    (gaussianGraphSplit G D 2 v.val)
  have hm (A : Finset V) : Measurable (fun z ↦ readoutInverseEnergy r
      (∑ o, ‖kernel c L s (effectWeight 0 h) A z o b‖ ^ 2)) :=
    (measurable_readoutInverseEnergy r).comp (Finset.measurable_fun_sum _ fun o _ ↦
      (kernel_measurable L s _ A o b).norm.pow_const 2)
  unfold columnMoment
  rw [← he.lintegral_comp (hm U), ← he.lintegral_comp (hm (insert v.val U))]
  refine le_trans (lintegral_prod _ ((hm U).comp he.measurable).aemeasurable).le ?_
  refine le_trans ?_ (lintegral_prod _ ((hm (insert v.val U)).comp he.measurable).aemeasurable).ge
  exact lintegral_mono fun y ↦ column_insert_bound v h hv y L s b hr

end PEPSProofs.ReadoutBorn.SevenBoundary
