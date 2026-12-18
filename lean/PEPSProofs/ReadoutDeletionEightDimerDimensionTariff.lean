import PEPSProofs.ReadoutDeletionEightDimerDimensionBond
import PEPSProofs.ReadoutDeletionEightDimerMomentReindex

/-! Transfer the certified D=6 tariffs to all higher dimensions with an
arbitrary fixed unit exterior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Decreasing any or all three dimensions can only increase the
normalized inverse moment. -/
theorem readoutDimerDimensionMoment_mono {a b d A B D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hA : a ≤ A) (hB : b ≤ B) (hD : d ≤ D)
    {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerDimensionMoment A B D r ≤ readoutDimerDimensionMoment a b d r :=
  (readoutDimerDimensionMoment_le_left ha hA B D hr).trans
    ((readoutDimerDimensionMoment_le_right hb hB a D hr).trans
      (readoutDimerDimensionMoment_le_bond hd hD a b hr))

theorem readoutDimerDimensionMoment_tariff {D i j : ℕ} (hD : 6 ≤ D)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3) :
    readoutDimerDimensionMoment (2 * D ^ i) (2 * D ^ j) D (8 / 3) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
  have hPi : 2 * 6 ^ i ≤ 2 * D ^ i := by gcongr
  have hPj : 2 * 6 ^ j ≤ 2 * D ^ j := by gcongr
  refine (ENNReal.rpow_le_rpow
    (readoutDimerDimensionMoment_mono (by positivity) (by positivity) (by decide) hPi hPj hD
      (by norm_num : (1 : ℝ) ≤ 8 / 3)) (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans ?_
  rw [readoutDimerDimensionMoment_eq_frobenius (by positivity) (by positivity) (by decide) (by norm_num)]
  exact EightDimerCertificate.inverseFrobenius_core_tariff hi hij hj

/-- The six ordinary closed-leg profiles retain the exact D=6
certificate for every D≥6 and every unit exterior. -/
theorem readoutDimerMoment_core_tariff_uniform {D i j : ℕ} (hD : 6 ≤ D)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    {E F R : Type*} [Fintype E] [Fintype F] [Fintype R]
    [DecidableEq E] [DecidableEq F] [DecidableEq R]
    (ψ : EuclideanSpace ℂ (E × (F × R))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z : EuclideanSpace ℂ (F × (Fin (2 * D ^ j) × Fin D)) ×
        EuclideanSpace ℂ (E × (Fin (2 * D ^ i) × Fin D)),
      readoutInverseEnergy (8 / 3)
        (‖readoutDimerVector ψ.ofLp (readoutDimerScale (2 * D ^ i) (2 * D ^ j) D) z.2 z.1‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
  refine (ENNReal.rpow_le_rpow
    (readoutDimerMoment_le_pure (by norm_num) ψ hψ _ (readoutDimerDimensionMoment (2 * D ^ i) (2 * D ^ j) D (8 / 3)) ?_)
    (by norm_num)).trans (readoutDimerDimensionMoment_tariff hD hi hij hj)
  intro φ hφ
  simp_rw [readoutDimerPure_norm_dimensionEnergy φ hφ]
  exact le_rfl

private def uniformGaussianRowEquiv {E I J K : Type*}
    [Fintype E] [Fintype I] [Fintype J] [Fintype K] (e : I ≃ J) :
    EuclideanSpace ℂ (E × (I × K)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (E × (J × K)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ ((Equiv.refl _).prodCongr (e.prodCongr (Equiv.refl _)))

private theorem uniform_norm_rowEquiv {E F R I J I' J' K : Type*}
    [Fintype E] [Fintype F] [Fintype R] [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype K]
    (e₁ : I ≃ I') (e₂ : J ≃ J') (ψ : E × (F × R) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (E × (I × K))) (y : EuclideanSpace ℂ (F × (J × K))) :
    ‖readoutDimerVector ψ c (uniformGaussianRowEquiv e₁ x) (uniformGaussianRowEquiv e₂ y)‖ =
      ‖readoutDimerVector ψ c x y‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (e₁.prodCongr (e₂.prodCongr (Equiv.refl R)))
  have h : readoutDimerVector ψ c (uniformGaussianRowEquiv e₁ x) (uniformGaussianRowEquiv e₂ y) =
      e (readoutDimerVector ψ c x y) := by
    ext z
    rfl
  rw [h, e.norm_map]

/-- The same tariff bound in the original endpoint row registers. -/
theorem readoutDimerMoment_core_tariff_uniform_of_equiv {D i j : ℕ} (hD : 6 ≤ D)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    {E F R I J : Type*} [Fintype E] [Fintype F] [Fintype R] [Fintype I] [Fintype J]
    [DecidableEq E] [DecidableEq F] [DecidableEq R]
    (e₁ : I ≃ Fin (2 * D ^ i)) (e₂ : J ≃ Fin (2 * D ^ j))
    (ψ : EuclideanSpace ℂ (E × (F × R))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z : EuclideanSpace ℂ (F × (J × Fin D)) × EuclideanSpace ℂ (E × (I × Fin D)),
      readoutInverseEnergy (8 / 3)
        (‖readoutDimerVector ψ.ofLp (readoutDimerScale (2 * D ^ i) (2 * D ^ j) D) z.2 z.1‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
  let L := uniformGaussianRowEquiv (E := E) (K := Fin D) e₁
  let R' := uniformGaussianRowEquiv (E := F) (K := Fin D) e₂
  have hL : MeasurePreserving L (stdGaussian _) (stdGaussian _) :=
    ⟨L.continuous.measurable, stdGaussian_map _⟩
  have hR : MeasurePreserving R' (stdGaussian _) (stdGaussian _) :=
    ⟨R'.continuous.measurable, stdGaussian_map _⟩
  have hT := readoutDimerMoment_core_tariff_uniform hD hi hij hj ψ hψ
  let c := readoutDimerScale (2 * D ^ i) (2 * D ^ j) D
  let test (z : EuclideanSpace ℂ (F × (Fin (2 * D ^ j) × Fin D)) ×
        EuclideanSpace ℂ (E × (Fin (2 * D ^ i) × Fin D))) :=
    readoutInverseEnergy (8 / 3) (‖readoutDimerVector ψ.ofLp c z.2 z.1‖ ^ 2)
  have hm : Measurable test := measurable_readoutDimerVector_inverse _ _ _
  change (∫⁻ z, test z ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤ _ at hT
  let μR := stdGaussian (EuclideanSpace ℂ (F × (J × Fin D)))
  let μL := stdGaussian (EuclideanSpace ℂ (E × (I × Fin D)))
  have hsR : IsFiniteMeasure μR := ⟨by rw [isProbabilityMeasure_stdGaussian.measure_univ]; exact ENNReal.one_lt_top⟩
  have hsL : IsFiniteMeasure μL := ⟨by rw [isProbabilityMeasure_stdGaussian.measure_univ]; exact ENNReal.one_lt_top⟩
  have sR := @instSFiniteOfSigmaFinite _ _ μR (@IsFiniteMeasure.toSigmaFinite _ _ μR hsR)
  have sL := @instSFiniteOfSigmaFinite _ _ μL (@IsFiniteMeasure.toSigmaFinite _ _ μL hsL)
  have hProd := @MeasurePreserving.prod _ _ _ _ _ _ _ _ μR _ μL _ sR sL _ _ hR hL
  rw [← hProd.lintegral_comp hm] at hT
  change (∫⁻ z, readoutInverseEnergy (8 / 3)
    (‖readoutDimerVector ψ.ofLp c (L z.2) (R' z.1)‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤ _ at hT
  simpa only [L, R', uniform_norm_rowEquiv] using hT

end PEPSProofs.ReadoutBorn
