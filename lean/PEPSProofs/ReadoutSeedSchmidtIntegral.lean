import PEPSProofs.ReadoutSeedSchmidtGram

/-! Integrate the one-vertex Schmidt comparison over the independent
unexposed tensors, using Schmidt frames fixed by the exterior alone. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem seedGaussianInverse_measurable {P I Q : Type*}
    [MeasurableSpace P] [Fintype I] [Fintype Q] [DecidableEq Q]
    (M : P → Matrix I Q ℂ) (hM : ∀ i j, Measurable (fun x ↦ M x i j)) :
    Measurable (fun x : P × EuclideanSpace ℂ Q ↦ seedInverseFourth (‖(M x.1).toEuclideanLin x.2‖ ^ 2)) := by
  apply seedInverseFourth_measurable.comp
  simp only [EuclideanSpace.norm_sq_eq]
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.pow_const ?_ 2
  apply Measurable.norm
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ ↦ ((hM i j).comp measurable_fst).mul ?_
  exact (show Measurable fun g : EuclideanSpace ℂ Q ↦ g j by fun_prop).comp measurable_snd

/-- The initial unit exterior vector determines the same finite Schmidt
mixture for every value of the other tensors. -/
theorem seedSchmidt_split_product
    {P I U E R : Type*} [MeasurableSpace P] [Fintype I] [Fintype U] [Fintype E] [Fintype R]
    [DecidableEq I] [DecidableEq U] [DecidableEq E]
    (μ : Measure P) (ψ : EuclideanSpace ℂ (E × R)) (hψ : ‖ψ‖ = 1)
    (T : P → I → U → R → ℂ) (hT : ∀ i u r, Measurable (fun p ↦ T p i u r)) :
    ∃ (w : Fin (min (Fintype.card E) (Fintype.card R)) → ℝ)
      (Y : Matrix R (Fin (min (Fintype.card E) (Fintype.card R))) ℂ),
      (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ (∀ a, ‖(WithLp.toLp 2 fun r ↦ Y r a :
        EuclideanSpace ℂ R)‖ = 1) ∧
      (∫⁻ x : P × EuclideanSpace ℂ (E × U),
        seedInverseFourth (‖(seedSchmidtContraction ψ.ofLp (T x.1)).toEuclideanLin x.2‖ ^ 2)
        ∂μ.prod (stdGaussian (EuclideanSpace ℂ (E × U)))) ≤
        ∑ a, ENNReal.ofReal (w a) *
          ∫⁻ x : P × EuclideanSpace ℂ U,
            seedInverseFourth (‖(seedSchmidtSlice (fun r ↦ Y r a) (T x.1)).toEuclideanLin x.2‖ ^ 2)
            ∂μ.prod (stdGaussian (EuclideanSpace ℂ U)) := by
  classical
  obtain ⟨w, Y, hw, hsum, hY, h⟩ := seedSchmidt_split (I := I) (U := U) ψ hψ
  refine ⟨w, Y, hw, hsum, hY, ?_⟩
  let f (x : P × EuclideanSpace ℂ (E × U)) :=
    seedInverseFourth (‖(seedSchmidtContraction ψ.ofLp (T x.1)).toEuclideanLin x.2‖ ^ 2)
  let g a (x : P × EuclideanSpace ℂ U) :=
    seedInverseFourth (‖(seedSchmidtSlice (fun r ↦ Y r a) (T x.1)).toEuclideanLin x.2‖ ^ 2)
  have hf : Measurable f := by
    refine seedGaussianInverse_measurable (fun p ↦ seedSchmidtContraction ψ.ofLp (T p)) ?_
    intro i u
    simp only [seedSchmidtContraction, Matrix.of_apply]
    exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hT i u.2 r)
  have hg (a : Fin (min (Fintype.card E) (Fintype.card R))) : Measurable (g a) := by
    refine seedGaussianInverse_measurable (fun p ↦ seedSchmidtSlice (fun r ↦ Y r a) (T p)) ?_
    intro i u
    simp only [seedSchmidtSlice, Matrix.of_apply]
    exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hT i u r)
  change (∫⁻ x, f x ∂μ.prod (stdGaussian (EuclideanSpace ℂ (E × U)))) ≤
    ∑ a, ENNReal.ofReal (w a) * ∫⁻ x, g a x ∂μ.prod (stdGaussian (EuclideanSpace ℂ U))
  rw [lintegral_prod _ hf.aemeasurable]
  have hinner (a : Fin (min (Fintype.card E) (Fintype.card R))) :
      Measurable (fun p ↦ ∫⁻ y, g a (p, y) ∂stdGaussian (EuclideanSpace ℂ U)) :=
    (hg a).lintegral_prod_right'
  simp_rw [lintegral_prod (g _) (hg _).aemeasurable, ← lintegral_const_mul _ (hinner _)]
  rw [← lintegral_finsetSum
    (f := fun a p ↦ ENNReal.ofReal (w a) * ∫⁻ y, g a (p, y) ∂stdGaussian (EuclideanSpace ℂ U))
    Finset.univ (fun a _ ↦ measurable_const.mul (hinner a))]
  exact lintegral_mono fun p ↦ h (T p)

end PEPSProofs.ReadoutBorn
