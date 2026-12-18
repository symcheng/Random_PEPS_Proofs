import PEPSProofs.ReadoutSeedPathKernel

/-! Transport the previously verified two-row Wishart calculation to the
bare three-vertex path law. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators ENNReal Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

def seedRawLeaf {D : ℕ} (x : SeedEndpoint D) : EuclideanSpace ℂ (SeedPathLeaf D) :=
  sampleEquiv (reindexSample (Equiv.prodComm (Fin D) (Fin 2))
    (gaussianArrayOfColumns ((MeasurableEquiv.piFinTwo (fun _ ↦ Sample (Fin D))).symm x)))

theorem seedRawLeaf_measurePreserving (D : ℕ) :
    MeasurePreserving (seedRawLeaf (D := D)) (seedEndpointLaw D)
      (stdGaussian (EuclideanSpace ℂ (SeedPathLeaf D))) := by
  have hmap : MeasurePreserving (sampleEquiv (ι := SeedPathLeaf D)) (law (SeedPathLeaf D))
      (stdGaussian (EuclideanSpace ℂ (SeedPathLeaf D))) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  exact hmap.comp ((reindexSample_measurePreserving (Equiv.prodComm (Fin D) (Fin 2))).comp
    ((gaussianArrayOfColumns_measurePreserving D).comp
      ((measurePreserving_piFinTwo (fun _ : Fin 2 ↦ law (Fin D))).symm _)))

theorem seedRawLeaf_entry {D : ℕ} (x : SeedEndpoint D) (i : Fin 2) (k : Fin D) :
    seedRawLeaf x (i, k) = seedWishartRows x.1 x.2 i k := by
  fin_cases i <;> rfl

theorem bareSeedPathVector_model {D : ℕ} (x z : SeedEndpoint D) (y : SeedMiddle D) :
    bareSeedPathVector (seedRawLeaf x) (sampleEquiv y) (seedRawLeaf z) =
      (purePathSeedMap x z).toEuclideanLin (sampleEquiv y) := by
  ext o
  rcases o with ⟨s, i, j⟩
  simp only [bareSeedPathVector, PiLp.toLp_apply, purePathSeedMap, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    seedRawLeaf_entry]
  rw [Finset.sum_eq_single s]
  · simp only [Matrix.one_apply_eq, one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · intro t _ ht
    simp [Matrix.one_apply_ne (Ne.symm ht)]
  · simp

private theorem purePathSeed_extended_finite {n : ℕ} (hn : 4 < n) :
    (∫⁻ w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1),
      seedInverseFourth (purePathSeedNormSq w.1.1 w.1.2 w.2)
      ∂((seedEndpointLaw (n + 1)).prod (seedEndpointLaw (n + 1))).prod (law (Fin 2 × (Fin (n + 1) × Fin (n + 1))))) < ∞ := by
  rw [lintegral_congr_ae ((purePathSeed_ae_pos hn).mono fun _ h ↦ seedInverseFourth_eq_of_pos h),
    ← ofReal_integral_eq_lintegral_ofReal (purePathSeed_inverse_fourth hn) (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

theorem bareSeedPath_extended_finite {n : ℕ} (hn : 4 < n) :
    (∫⁻ w : (EuclideanSpace ℂ (SeedPathLeaf (n + 1)) × EuclideanSpace ℂ (SeedPathLeaf (n + 1))) ×
        EuclideanSpace ℂ (SeedPathCenter (n + 1)),
      seedInverseFourth (‖bareSeedPathVector w.1.1 w.2 w.1.2‖ ^ 2)
      ∂((stdGaussian (EuclideanSpace ℂ (SeedPathLeaf (n + 1)))).prod
        (stdGaussian (EuclideanSpace ℂ (SeedPathLeaf (n + 1))))).prod
          (stdGaussian (EuclideanSpace ℂ (SeedPathCenter (n + 1))))) < ∞ := by
  let I := SeedPathLeaf (n + 1)
  let J := SeedPathCenter (n + 1)
  let f (w : (EuclideanSpace ℂ I × EuclideanSpace ℂ I) × EuclideanSpace ℂ J) :=
    seedInverseFourth (‖bareSeedPathVector w.1.1 w.2 w.1.2‖ ^ 2)
  have hf : Measurable f := by
    apply seedInverseFourth_measurable.comp
    simp only [EuclideanSpace.norm_sq_eq]
    refine Finset.measurable_sum _ fun o _ ↦ Measurable.pow_const (Measurable.norm ?_) 2
    simp only [bareSeedPathVector, PiLp.toLp_apply]
    refine Finset.measurable_sum _ fun b _ ↦ ?_
    fun_prop
  have hm : MeasurePreserving (sampleEquiv (ι := J)) (law J) (stdGaussian (EuclideanSpace ℂ J)) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  let _ : SFinite (seedEndpointLaw (n + 1)) :=
    inferInstanceAs (SFinite ((law (Fin (n + 1))).prod (law (Fin (n + 1)))))
  have hMap := ((seedRawLeaf_measurePreserving (n + 1)).prod
    (seedRawLeaf_measurePreserving (n + 1))).prod hm
  change (∫⁻ w, f w ∂_) < ∞
  rw [← hMap.lintegral_comp hf]
  have hEq (w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1)) :
      f (((seedRawLeaf w.1.1), seedRawLeaf w.1.2), sampleEquiv w.2) =
        seedInverseFourth (purePathSeedNormSq w.1.1 w.1.2 w.2) := by
    unfold f purePathSeedNormSq
    rw [bareSeedPathVector_model]
  simp only [Prod.map, hEq]
  exact purePathSeed_extended_finite hn

end PEPSProofs.ReadoutBorn
