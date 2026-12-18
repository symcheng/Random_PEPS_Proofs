import PEPSProofs.FrontierContactScalar
import PEPSProofs.FrontierContactWiring
import PEPSProofs.FrontierActualLocalBounds

/-! All local sector bounds for the actual bond-five Gaussian graph. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

set_option maxHeartbeats 1800000 in
theorem gaussian_localSectorBounds (hp : 1 < p) (hdegree : ∀ v, G.degree v = 4)
    (U : Finset V) (w : V) :
    LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) U (insert w U)) := by
  classical
  apply localSectorBounds_of_active_contact hp hdegree U w
  intro c x hxU _ hsel _ _
  let E := fun d : Cut G ↦ d.observedErrorMean (p := p) U (insert w U)
  let μ := gaussianGraphLaw G 5 p
  let hx := c.root_not_removed x hsel
  have hxU' : x ∈ insert w U := Finset.mem_insert_of_mem hxU
  by_cases hS : c.selectedEndpoints ⊆ U
  · have hS' : c.selectedEndpoints ⊆ insert w U := hS.trans (Finset.subset_insert _ _)
    obtain ⟨hint, hRaw⟩ := c.integral_actual_contact_scalar_charge x hx hp hsel U (insert w U) hS hS'
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    have hEq2 := (charges_at_two (c.profile x).1 (c.profile x).2).2.2
    have hMono := (charges_decrease (by norm_num : (2 : ℝ) ≤ 2) hp2 hsel (c.profile x).2).2.2
    have hW : (0 : ℝ) ≤ (c.spectatorWeight x : ℝ) := by exact_mod_cast (c.spectatorWeight_pos x).le
    have hH : (0 : ℝ) ≤ (c.spectatorHaarProduct x : ℝ) := by
      exact_mod_cast c.spectatorHaarProduct_nonneg x hdegree
    have hC : 0 ≤ c.childErrors x (c.scalarChoices x) false E := by
      unfold childErrors
      exact Finset.sum_nonneg fun J _ ↦ mul_nonneg (by unfold choiceCoefficient; positivity)
        (observedErrorMean_nonneg _ U (insert w U))
    have hB : (∫ z, c.contactScalarEnergy x hx z U (insert w U) ∂μ) ≤ c.scalarError x E :=
      hRaw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMono.trans_eq hEq2) hW) hH) hC)
    exact c.observedErrorMean_active_contact_of_scalar x hx hp hsel U (insert w U) hxU hxU'
      (c.scalarError x E) hint hB
  · obtain ⟨v, hv, hvU⟩ := Finset.not_subset.mp hS
    have hz : ∀ᵐ z ∂μ, c.contactScalarEnergy x hx z U (insert w U) = 0 := by
      filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := 5) (p := p) (by decide) hp] with z hz
      rw [contactScalarEnergy, c.observedProfileEnergy_inactive _ U v hv hvU (hz (c.fullDeletion v) U), mul_zero]
    have hint : Integrable (fun z ↦ c.contactScalarEnergy x hx z U (insert w U)) μ :=
      (integrable_const (0 : ℝ)).congr (hz.mono fun _ h ↦ h.symm)
    have hB : (∫ z, c.contactScalarEnergy x hx z U (insert w U) ∂μ) ≤ 0 := by
      rw [integral_congr_ae hz, integral_zero]
    refine (c.observedErrorMean_active_contact_of_scalar x hx hp hsel U (insert w U) hxU hxU'
      0 hint hB).trans ?_
    change (Real.sqrt (c.matrixError x E) + Real.sqrt 0) ^ 2 ≤ _
    have hb : Real.sqrt 0 ≤ Real.sqrt (c.scalarError x E) := by simp
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_le_add_right hb (Real.sqrt (c.matrixError x E))) 2

end PEPSProofs.FrontierFive.Cut
