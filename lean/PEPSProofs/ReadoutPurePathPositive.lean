import PEPSProofs.ReadoutSeedCovarianceJensen

/-! The pure path energy is positive almost surely. Its inverse fourth
moment therefore agrees with the extended moment used in the Schmidt step. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal InnerProductSpace

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem seedGaussianOutput_ae_ne_zero {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [DecidableEq I] [DecidableEq J] (M : Matrix I J ℂ) (h : (M * Mᴴ).PosDef) :
    ∀ᵐ g ∂stdGaussian (EuclideanSpace ℂ J), M.toEuclideanLin g ≠ 0 := by
  classical
  let t := EuclideanSpace.single (Classical.choice (inferInstance : Nonempty I)) (1 : ℂ)
  have ht : t ≠ 0 := by simp [t]
  let a := Mᴴ.toEuclideanLin t
  have ha : a ≠ 0 := by
    intro ha
    have hprod : (M * Mᴴ).toEuclideanLin t = 0 := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      change M.toEuclideanLin a = 0
      rw [ha, map_zero]
    have hvec : (M * Mᴴ) *ᵥ t.ofLp = 0 := by
      exact congrArg WithLp.ofLp hprod
    have hvec0 := h.mulVec_injective (hvec.trans (Matrix.mulVec_zero _).symm)
    exact ht (WithLp.ofLp_injective _ hvec0)
  have h_meas : Measurable (realField a) := by unfold realField; fun_prop
  have hnorm : ‖a‖₊ ^ 2 ≠ 0 := by simpa using ha
  have := nullSingletonClass_gaussianReal (μ := 0) hnorm
  have hscalar : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℂ J), realField a g ≠ 0 := by
    rw [ae_iff]
    have hs : {g | ¬realField a g ≠ 0} = realField a ⁻¹' {0} := by
      ext g
      simp
    rw [hs]
    rw [← Measure.map_apply h_meas (measurableSet_singleton 0), realField_law, measure_singleton]
  filter_upwards [hscalar] with g hg hg0
  apply hg
  change ⟪a, g⟫_ℝ = 0
  rw [real_inner_comm]
  rw [seedEuclidean_real_inner_eq]
  change (⟪g, Mᴴ.toEuclideanLin t⟫_ℂ).re = 0
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hg0]
  simp

private theorem purePathSeed_slice_pos {d : ℕ} (x y : SeedEndpoint d)
    (hx : 0 < seedWishartDet x.1 x.2) (hy : 0 < seedWishartDet y.1 y.2) :
    ∀ᵐ z ∂law (Fin 2 × (Fin d × Fin d)), 0 < purePathSeedNormSq x y z := by
  let M := purePathSeedMap x y
  let m : ℝ := (seedWishartInvTrace x.1 x.2)⁻¹ * (seedWishartInvTrace y.1 y.2)⁻¹
  have hm : 0 < m := mul_pos (inv_pos.mpr (seedWishartInvTrace_pos x.1 x.2 hx))
    (inv_pos.mpr (seedWishartInvTrace_pos y.1 y.2 hy))
  have h_floor : (M * Mᴴ - (m : ℂ) • 1).PosSemidef := purePathSeedMap_gram_floor x y hx hy
  have h_pos : ((m : ℂ) • (1 : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hm)
  have hGram : (M * Mᴴ).PosDef := by
    simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add h_floor h_pos
  have h_map : MeasurePreserving (sampleEquiv (ι := Fin 2 × (Fin d × Fin d))) (law (Fin 2 × (Fin d × Fin d)))
      (stdGaussian (EuclideanSpace ℂ (Fin 2 × (Fin d × Fin d)))) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  filter_upwards [h_map.quasiMeasurePreserving.ae (seedGaussianOutput_ae_ne_zero M hGram)] with z hz
  exact sq_pos_of_pos (norm_pos_iff.mpr hz)

theorem purePathSeed_ae_pos {n : ℕ} (hn : 4 < n) :
    ∀ᵐ w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1)
      ∂((seedEndpointLaw (n + 1)).prod (seedEndpointLaw (n + 1))).prod (law (Fin 2 × (Fin (n + 1) × Fin (n + 1)))),
      0 < purePathSeedNormSq w.1.1 w.1.2 w.2 := by
  let μ := seedEndpointLaw (n + 1)
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((law (Fin (n + 1))).prod (law (Fin (n + 1)))))
  let ν := law (Fin 2 × (Fin (n + 1) × Fin (n + 1)))
  let f (w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1)) :=
    purePathSeedNormSq w.1.1 w.1.2 w.2
  have h_meas : Measurable f := purePathSeedNormSq_measurable (n + 1)
  change ∀ᵐ w ∂(μ.prod μ).prod ν, 0 < f w
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const h_meas)]
  have h_det : ∀ᵐ x ∂μ, 0 < seedWishartDet x.1 x.2 := (seedWishart_inverse_trace_fourth hn).1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae h_det,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h_det] with x hx hy
  exact purePathSeed_slice_pos x.1 x.2 hx hy

theorem normalizedPurePathSeed_inverse_fourth_finite {n : ℕ} (hn : 4 < n) :
    (∫⁻ w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1),
      seedInverseFourth (normalizedPurePathSeed w.1.1 w.1.2 w.2)
      ∂((seedEndpointLaw (n + 1)).prod (seedEndpointLaw (n + 1))).prod (law (Fin 2 × (Fin (n + 1) × Fin (n + 1))))) < ∞ := by
  have hpos : ∀ᵐ w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1)
      ∂((seedEndpointLaw (n + 1)).prod (seedEndpointLaw (n + 1))).prod (law (Fin 2 × (Fin (n + 1) × Fin (n + 1)))),
      0 < normalizedPurePathSeed w.1.1 w.1.2 w.2 := by
    filter_upwards [purePathSeed_ae_pos hn] with w hw
    rw [normalizedPurePathSeed_eq_raw]
    exact div_pos hw (by positivity)
  have h := lintegral_congr_ae (hpos.mono fun _ h ↦ seedInverseFourth_eq_of_pos h)
  rw [h, ← ofReal_integral_eq_lintegral_ofReal (normalizedPurePathSeed_inverse_fourth hn)
    (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

end PEPSProofs.ReadoutBorn
