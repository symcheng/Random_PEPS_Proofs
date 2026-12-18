import PEPSProofs.ReadoutPurePathSeed

/-! Inverse fourth moment of the genuine three-site path after specializing
the three exterior-leg states to a product. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem stdGaussian_inverse_fourth_norm_finite {I : Type*} [Fintype I] (hI : 4 < Fintype.card I) :
    (∫⁻ y : EuclideanSpace ℂ I, ENNReal.ofReal ((‖y‖ ^ 2)⁻¹ ^ 4) ∂stdGaussian (EuclideanSpace ℂ I)) < ∞ := by
  let f (y : EuclideanSpace ℂ I) := ENNReal.ofReal ((‖y‖ ^ 2)⁻¹ ^ 4)
  have h_f : Measurable f := (((continuous_norm.pow 2).measurable.inv).pow_const 4).ennreal_ofReal
  have h_map : MeasurePreserving (sampleEquiv (ι := I)) (law I) (stdGaussian (EuclideanSpace ℂ I)) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  have h_split (x : Sample I) : f (sampleEquiv x) = ENNReal.ofReal ((‖reindexSample (Fintype.equivFin I) x‖ ^ 2)⁻¹ ^ 4) := by
    simp only [f, LinearIsometryEquiv.norm_map]
  change (∫⁻ y, f y ∂stdGaussian (EuclideanSpace ℂ I)) < ∞
  rw [← h_map.lintegral_comp h_f]
  simp_rw [h_split]
  have h_meas : Measurable (fun x : Sample (Fin (Fintype.card I)) ↦ ENNReal.ofReal ((‖x‖ ^ 2)⁻¹ ^ 4)) :=
    (((continuous_norm.pow 2).measurable.inv).pow_const 4).ennreal_ofReal
  rw [(reindexSample_measurePreserving (Fintype.equivFin I)).lintegral_comp h_meas,
    ← ofReal_integral_eq_lintegral_ofReal (seedInverseEnergy_integrable hI) (ae_of_all _ (fun _ ↦ by positivity))]
  exact ENNReal.ofReal_lt_top

/-- Two independent Gaussian rows form one endpoint. -/
def seedEndpointLaw (d : ℕ) : Measure (SeedEndpoint d) := (law (Fin d)).prod (law (Fin d))

/-- Conditional on nonsingular endpoints, the central integration costs the
product of their inverse-trace fourth powers times a finite eight-coordinate
Gaussian inverse moment. -/
theorem purePathSeed_slice_inverse_fourth {d : ℕ} (x y : SeedEndpoint d)
    (hx : 0 < seedWishartDet x.1 x.2) (hy : 0 < seedWishartDet y.1 y.2) :
    (∫⁻ z, ENNReal.ofReal ((purePathSeedNormSq x y z)⁻¹ ^ 4) ∂law (Fin 2 × (Fin d × Fin d))) ≤
      ENNReal.ofReal (seedWishartInvTrace x.1 x.2 ^ 4 * seedWishartInvTrace y.1 y.2 ^ 4) *
        ∫⁻ u : EuclideanSpace ℂ (Fin 2 × (Fin 2 × Fin 2)), ENNReal.ofReal ((‖u‖ ^ 2)⁻¹ ^ 4)
          ∂stdGaussian (EuclideanSpace ℂ (Fin 2 × (Fin 2 × Fin 2))) := by
  let M := purePathSeedMap x y
  let m : ℝ := (seedWishartInvTrace x.1 x.2)⁻¹ * (seedWishartInvTrace y.1 y.2)⁻¹
  have hm : 0 < m := mul_pos (inv_pos.mpr (seedWishartInvTrace_pos x.1 x.2 hx))
    (inv_pos.mpr (seedWishartInvTrace_pos y.1 y.2 hy))
  have h_floor : (M * Mᴴ - (m : ℂ) • 1).PosSemidef := purePathSeedMap_gram_floor x y hx hy
  have h_map : MeasurePreserving (sampleEquiv (ι := Fin 2 × (Fin d × Fin d))) (law (Fin 2 × (Fin d × Fin d)))
      (stdGaussian (EuclideanSpace ℂ (Fin 2 × (Fin d × Fin d)))) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  have h_meas : Measurable (fun z : EuclideanSpace ℂ (Fin 2 × (Fin d × Fin d)) ↦
      ENNReal.ofReal ((‖M.toEuclideanLin z‖ ^ 2)⁻¹ ^ 4)) :=
    ((((continuous_norm.comp M.toEuclideanLin.continuous_of_finiteDimensional).pow 2).measurable.inv).pow_const 4).ennreal_ofReal
  unfold purePathSeedNormSq
  rw [h_map.lintegral_comp h_meas]
  have h := seedGaussianOutput_invFourth_bound M hm h_floor
  simpa only [m, _root_.mul_inv_rev, inv_inv, mul_pow, mul_comm (seedWishartInvTrace y.1 y.2 ^ 4)] using h

/-- The three-site pure path on the three independent native Gaussian
arrays has finite inverse fourth moment for every bond dimension at least
six. -/
theorem purePathSeed_inverse_fourth {n : ℕ} (hn : 4 < n) :
    Integrable (fun w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1) ↦
      (purePathSeedNormSq w.1.1 w.1.2 w.2)⁻¹ ^ 4)
      (((seedEndpointLaw (n + 1)).prod (seedEndpointLaw (n + 1))).prod (law (Fin 2 × (Fin (n + 1) × Fin (n + 1))))) := by
  let μ := seedEndpointLaw (n + 1)
  let ν := law (Fin 2 × (Fin (n + 1) × Fin (n + 1)))
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((law (Fin (n + 1))).prod (law (Fin (n + 1)))))
  let C := ∫⁻ u : EuclideanSpace ℂ (Fin 2 × (Fin 2 × Fin 2)), ENNReal.ofReal ((‖u‖ ^ 2)⁻¹ ^ 4)
    ∂stdGaussian (EuclideanSpace ℂ (Fin 2 × (Fin 2 × Fin 2)))
  let W (x : SeedEndpoint (n + 1)) := ENNReal.ofReal (seedWishartInvTrace x.1 x.2 ^ 4)
  have hC : C < ∞ := stdGaussian_inverse_fourth_norm_finite (by norm_num : 4 < Fintype.card (Fin 2 × (Fin 2 × Fin 2)))
  have hW : (∫⁻ x, W x ∂μ) < ∞ := by
    unfold W μ seedEndpointLaw
    rw [← ofReal_integral_eq_lintegral_ofReal (seedWishart_inverse_trace_fourth hn).2
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  let f (w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1)) :=
    (purePathSeedNormSq w.1.1 w.1.2 w.2)⁻¹ ^ 4
  have hm : Measurable f := ((purePathSeedNormSq_measurable (n + 1)).inv).pow_const 4
  have h0 : 0 ≤ᵐ[(μ.prod μ).prod ν] f := ae_of_all _ fun w ↦ by unfold f; positivity
  change Integrable f ((μ.prod μ).prod ν)
  rw [← lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have h_det : ∀ᵐ x ∂μ, 0 < seedWishartDet x.1 x.2 := (seedWishart_inverse_trace_fourth hn).1
  have h_le : (∫⁻ x, ∫⁻ z, ENNReal.ofReal (f (x, z)) ∂ν ∂μ.prod μ) ≤ ∫⁻ x, W x.1 * W x.2 * C ∂μ.prod μ := by
    apply lintegral_mono_ae
    have h₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae h_det
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h_det
    filter_upwards [h₁, h₂] with x hx hy
    have h := purePathSeed_slice_inverse_fourth x.1 x.2 hx hy
    simpa only [f, W, C, ν, ENNReal.ofReal_mul (pow_nonneg (seedWishartInvTrace_pos x.1.1 x.1.2 hx).le _)] using h
  apply ne_of_lt (h_le.trans_lt ?_)
  have h_W : Measurable W := ((seedWishartInvTrace_measurable (n + 1)).pow_const 4).ennreal_ofReal
  have h_meas : Measurable (fun x : SeedEndpoint (n + 1) × SeedEndpoint (n + 1) ↦ W x.1 * W x.2) :=
    (h_W.comp measurable_fst).mul (h_W.comp measurable_snd)
  rw [lintegral_mul_const'' C h_meas.aemeasurable, lintegral_prod_mul h_W.aemeasurable h_W.aemeasurable]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hW hW) hC

end PEPSProofs.ReadoutBorn
