import PEPSProofs.FrontierCutPositivity
import PEPSProofs.FrontierSelectedChannel

/-! Measurability and conditioning of the actual cut states. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped Matrix BigOperators ComplexConjugate

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

@[fun_prop]
theorem measurable_gaussianCutGram (c : Cut G) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.cutGram (gaussianGraphRows z) U) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [cutGram_apply]
  refine Finset.measurable_fun_sum _ fun ket _ ↦ Finset.measurable_fun_sum _ fun bra _ ↦
    Finset.measurable_fun_prod _ fun v _ ↦ ?_
  by_cases h : v.val ∈ U
  · simp only [activityOperators, h, ite_true, activeGram, Matrix.of_apply]
    fun_prop
  · simpa only [activityOperators, h, ite_false] using measurable_const

@[fun_prop]
theorem measurable_gaussianCutState (c : Cut G) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.cutState (gaussianGraphRows z) U) := by
  have hF := c.measurable_gaussianCutGram (D := D) (p := p) U
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [cutState, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
  exact (Finset.measurable_fun_sum _ fun k _ ↦ ((measurable_pi_apply k).comp ((measurable_pi_apply k).comp hF))).inv.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF))

@[fun_prop]
theorem measurable_gaussianSelectedState (c : Cut G) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.selectedState (gaussianGraphRows z) U) := by
  have hF := c.measurable_gaussianCutState (D := D) (p := p) U
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [selectedState, Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    (measurable_pi_apply (c.splitBoundary.symm (j, k))).comp
      ((measurable_pi_apply (c.splitBoundary.symm (i, k))).comp hF)

/-- The selected state of a deleted root is unchanged when one changes the
Gaussian sample at that root. -/
theorem gaussianSelectedState_split_deleted (c : Cut G) (U : Finset V) (v : V) (hv : v ∈ c.removed)
    (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v) :
    c.selectedState (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) U =
      c.selectedState (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, b))) U := by
  apply c.selectedState_congr
  · intro w
    have hw : w.val ≠ v := fun h ↦ w.property (h.symm ▸ hv)
    funext s j
    change coordinate (s, Fintype.equivFin _ j) ((splitFreshVertex v).symm (r, a) w.val) =
      coordinate (s, Fintype.equivFin _ j) ((splitFreshVertex v).symm (r, b) w.val)
    have ha := splitFreshVertex_symm_off_root v (r, a) ⟨w.val, hw⟩
    have hb := splitFreshVertex_symm_off_root v (r, b) ⟨w.val, hw⟩
    exact congrArg (coordinate (s, Fintype.equivFin _ j)) (ha.trans hb.symm)
  · intro _
    rfl

end PEPSProofs.FrontierFive.Cut
