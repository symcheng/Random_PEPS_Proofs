import PEPSProofs.AmplitudeFinitePowersRadialProduct
import PEPSProofs.AmplitudeFinitePowersMixed
import PEPSProofs.AmplitudeFinitePowersSwitch

/-! Normalize all sites except the fresh root, leaving the latter as an independent Gaussian probe. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ProbabilityTheory QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {U S T : Finset V} {v : V}

/-- Normalize all singleton scales in S and put back just those from T. -/
def rescaled (S T : Finset V) (x : gaussianGraphSamples G D 1) :=
  unitPatchNorm (gaussianGraphRows x) S * ∏ v ∈ T, rowScale (x v)

omit [NeZero D] in
theorem measurable_rescaled (S T : Finset V) :
    Measurable (rescaled S T : gaussianGraphSamples G D 1 → ℝ) := by
  unfold rescaled unitPatchNorm
  refine ((measurable_gaussianGraph_partialContraction _).div ?_).mul ?_
  · exact Finset.measurable_fun_prod _ (fun v _ ↦ measurable_gaussianGraph_partialContraction _)
  · apply Finset.measurable_fun_prod
    intro v _
    unfold rowScale
    fun_prop

theorem singleton_rowScale (x : gaussianGraphSamples G D 1) (v : V) :
    partition {v} x = rowScale (x v) := by
  rw [partition, singleton_contraction, gram_numbering, Matrix.trace_submatrix_equiv,
    row_trace_radius, Complex.ofReal_re, rowScale, Fintype.card_fin]

theorem rescaled_full (S : Finset V) :
    rescaled S S =ᵐ[gaussianGraphLaw G D 1] partition S := by
  filter_upwards [ae_all_iff.mpr (fun v : V ↦
    partition_positive (G := G) (D := D) {v})] with x hx
  change partition S x / (∏ v ∈ S, partition {v} x) * (∏ v ∈ S, rowScale (x v)) = _
  simp_rw [← singleton_rowScale]
  exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hx v).ne')

theorem rescaled_smul (S : Finset V) (hv : v ∉ T)
    (r : gaussianGraphOutsideSamples G D 1 v) (a : ℝ) (ha : 0 < a)
    (u : gaussianGraphSiteSample G D 1 v) :
    let e := gaussianGraphSplit G D 1 v
    rescaled S T (e.symm (r, a • u)) = rescaled S T (e.symm (r, u)) := by
  intro e
  have ho (w : V) (h : w ≠ v) (b : gaussianGraphSiteSample G D 1 v) :
      e.symm (r, b) w = r ⟨w, h⟩ :=
    splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 1) v (r, b) ⟨w, h⟩
  have hr (b : gaussianGraphSiteSample G D 1 v) : e.symm (r, b) v = b :=
    splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D 1) v (r, b)
  unfold rescaled
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun w hw ↦ ?_)
  · apply Complex.ofReal_injective
    rw [norm_contraction, norm_contraction]
    refine congrArg (fun M ↦
       doubleContraction (profile S M) / (D : ℂ) ^ Fintype.card (ManyBody.Edge G)) ?_
    funext w
    by_cases h : w = v
    · subst w
      simp only [hr, siteFluctuation, fluctuation, normalizedGaussianWishart_real_smul ha.ne']
    · simp only [ho w h]
  · have h : w ≠ v := fun h ↦ hv (h ▸ hw)
    rw [ho w h, ho w h]

omit [NeZero D] in
theorem rescaled_insert (S : Finset V) (hv : v ∉ T) (x : gaussianGraphSamples G D 1) :
    rescaled S (insert v T) x = rowScale (x v) * rescaled S T x := by
  rw [rescaled, rescaled, Finset.prod_insert hv, mul_left_comm]

theorem rescaled_step (S : Finset V) (hv : v ∉ T) (k : ℕ) :
    (∫ x, rescaled S (insert v T) x ^ k ∂gaussianGraphLaw G D 1) =
      (∫ x, rowScale x ^ k ∂gaussianGraphSiteLaw G D 1 v) *
        ∫ x, rescaled S T x ^ k ∂gaussianGraphLaw G D 1 := by
  let e := gaussianGraphSplit G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have he (z : gaussianGraphOutsideSamples G D 1 v × gaussianGraphSiteSample G D 1 v) :
      e.symm z v = z.2 := splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D 1) v z
  rw [← hs.integral_comp' (fun x ↦ rescaled S (insert v T) x ^ k),
    ← hs.integral_comp' (fun x ↦ rescaled S T x ^ k)]
  simp_rw [rescaled_insert S hv, he, mul_pow]
  exact radial_product (I := Fin (Fintype.card (SiteIndex G D v))) (gaussianGraphOutsideLaw G D 1 v)
    (F := fun z ↦ rescaled S T (e.symm z) ^ k)
    (((measurable_rescaled S T).comp e.symm.measurable).pow_const k)
    (fun r a ha u ↦ congrArg (· ^ k) (rescaled_smul S hv r a ha u)) k

theorem rescaled_extend (S : Finset V) (h : Disjoint U T) (k : ℕ) :
    (∫ x, rescaled S (U ∪ T) x ^ k ∂gaussianGraphLaw G D 1) =
      (∏ v ∈ U, ∫ x, rowScale x ^ k ∂gaussianGraphSiteLaw G D 1 v) *
        ∫ x, rescaled S T x ^ k ∂gaussianGraphLaw G D 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert w W hw ih =>
    obtain ⟨ht, hd⟩ := Finset.disjoint_insert_left.mp h
    have hwt : w ∉ W ∪ T := by simp [hw, ht]
    rw [Finset.insert_union, rescaled_step S hwt, ih hd, Finset.prod_insert hw, mul_assoc]

theorem partition_radial (hv : v ∉ U) (k : ℕ) :
    (∫ x, partition (insert v U) x ^ k ∂gaussianGraphLaw G D 1) =
      (∏ w ∈ U, ∫ x, rowScale x ^ k ∂gaussianGraphSiteLaw G D 1 w) *
        ∫ x, rescaled (insert v U) {v} x ^ k ∂gaussianGraphLaw G D 1 := by
  have hd : Disjoint U {v} := by simpa
  rw [← rescaled_extend _ hd, Finset.union_comm, Finset.singleton_union]
  exact integral_congr_ae ((rescaled_full _).symm.mono fun x h ↦ congrArg (· ^ k) h)

end PEPSProofs.AmplitudeFinitePowers
