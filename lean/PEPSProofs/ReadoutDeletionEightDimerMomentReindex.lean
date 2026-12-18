import PEPSProofs.ReadoutDeletionEightDimerArrayReindex

/-! Change from the original endpoint row registers to the numbered
registers of the already certified dimer moment. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {E F R I J I' J' K : Type*}
  [Fintype E] [Fintype F] [Fintype R] [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype K]

private def dimerGaussianRowEquiv (e : I ≃ I') :
    EuclideanSpace ℂ (E × (I × K)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (E × (I' × K)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ ((Equiv.refl _).prodCongr (e.prodCongr (Equiv.refl _)))

private theorem norm_readoutDimerVector_rowEquiv (e₁ : I ≃ I') (e₂ : J ≃ J')
    (ψ : E × (F × R) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (E × (I × K))) (y : EuclideanSpace ℂ (F × (J × K))) :
    ‖readoutDimerVector ψ c (dimerGaussianRowEquiv e₁ x) (dimerGaussianRowEquiv e₂ y)‖ =
      ‖readoutDimerVector ψ c x y‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (e₁.prodCongr (e₂.prodCongr (Equiv.refl R)))
  have h : readoutDimerVector ψ c (dimerGaussianRowEquiv e₁ x) (dimerGaussianRowEquiv e₂ y) =
      e (readoutDimerVector ψ c x y) := by
    ext z
    rfl
  rw [h, e.norm_map]

theorem measurable_readoutDimerVector_inverse (r : ℝ) (ψ : E × (F × R) → ℂ) (c : ℂ) :
    Measurable (fun z : EuclideanSpace ℂ (F × (J × K)) × EuclideanSpace ℂ (E × (I × K)) ↦
      readoutInverseEnergy r (‖readoutDimerVector ψ c z.2 z.1‖ ^ 2)) := by
  apply (measurable_readoutInverseEnergy r).comp
  simp only [EuclideanSpace.norm_sq_eq, readoutDimerVector]
  refine Finset.measurable_fun_sum _ fun o _ ↦ (Measurable.norm ?_).pow_const _
  refine Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_sum _ fun f _ ↦
    Finset.measurable_fun_sum _ fun k _ ↦ ?_
  fun_prop

/-- The dimer tariff for the same-size native row registers. The
transport uses only Gaussian isometries. -/
theorem readoutDimerMoment_core_tariff_of_equiv {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (e₁ : I ≃ Fin (2 * 6 ^ i)) (e₂ : J ≃ Fin (2 * 6 ^ j))
    [DecidableEq E] [DecidableEq F] [DecidableEq R] [DecidableEq I] [DecidableEq J]
    (ψ : EuclideanSpace ℂ (E × (F × R))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z : EuclideanSpace ℂ (F × (J × Fin 6)) × EuclideanSpace ℂ (E × (I × Fin 6)),
      readoutInverseEnergy (8 / 3)
        (‖readoutDimerVector ψ.ofLp (readoutDimerScale (2 * 6 ^ i) (2 * 6 ^ j) 6) z.2 z.1‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
  let L := dimerGaussianRowEquiv (E := E) (K := Fin 6) e₁
  let R' := dimerGaussianRowEquiv (E := F) (K := Fin 6) e₂
  have hL : MeasurePreserving L (stdGaussian _) (stdGaussian _) :=
    ⟨L.continuous.measurable, stdGaussian_map _⟩
  have hR : MeasurePreserving R' (stdGaussian _) (stdGaussian _) :=
    ⟨R'.continuous.measurable, stdGaussian_map _⟩
  have hT := readoutDimerMoment_core_tariff hi hij hj ψ hψ
  let c := readoutDimerScale (2 * 6 ^ i) (2 * 6 ^ j) 6
  let test (z : EuclideanSpace ℂ (F × (Fin (2 * 6 ^ j) × Fin 6)) ×
        EuclideanSpace ℂ (E × (Fin (2 * 6 ^ i) × Fin 6))) :=
    readoutInverseEnergy (8 / 3) (‖readoutDimerVector ψ.ofLp c z.2 z.1‖ ^ 2)
  have hm : Measurable test := measurable_readoutDimerVector_inverse _ _ _
  change (∫⁻ z, test z ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤ _ at hT
  let μR := stdGaussian (EuclideanSpace ℂ (F × (J × Fin 6)))
  let μL := stdGaussian (EuclideanSpace ℂ (E × (I × Fin 6)))
  have hsR : IsFiniteMeasure μR := ⟨by rw [isProbabilityMeasure_stdGaussian.measure_univ]; exact ENNReal.one_lt_top⟩
  have hsL : IsFiniteMeasure μL := ⟨by rw [isProbabilityMeasure_stdGaussian.measure_univ]; exact ENNReal.one_lt_top⟩
  have sR := @instSFiniteOfSigmaFinite _ _ μR (@IsFiniteMeasure.toSigmaFinite _ _ μR hsR)
  have sL := @instSFiniteOfSigmaFinite _ _ μL (@IsFiniteMeasure.toSigmaFinite _ _ μL hsL)
  have hProd := @MeasurePreserving.prod _ _ _ _ _ _ _ _ μR _ μL _ sR sL _ _ hR hL
  have hChange := hProd.lintegral_comp hm
  rw [← hChange] at hT
  change (∫⁻ z, readoutInverseEnergy (8 / 3)
    (‖readoutDimerVector ψ.ofLp c (L z.2) (R' z.1)‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤ _ at hT
  simpa only [L, R', norm_readoutDimerVector_rowEquiv] using hT

end PEPSProofs.ReadoutBorn
