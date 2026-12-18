import PEPSProofs.CheckerboardSevenGiftDimerTrace

/-! Exact conditional angular positive moments when the recipient
retains the internal Gaussian covariance and a donated covariance. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private def dimerTensorUnitary {D K : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (V : Matrix.unitaryGroup (Fin K) ℂ) : Matrix.unitaryGroup (Fin D × Fin K) ℂ :=
  ⟨U.val ⊗ₖ V.val, Matrix.kronecker_mem_unitary U.property V.property⟩

theorem dimer_kronecker_diagonalize {D K : ℕ}
    (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let U := dimerTensorUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary
    U.valᴴ * (A ⊗ₖ B) * U.val =
      Matrix.diagonal (fun i : Fin D × Fin K ↦ ((hA.eigenvalues i.1 * hB.eigenvalues i.2 : ℝ) : ℂ)) := by
  have hdA := hA.conjStarAlgAut_star_eigenvectorUnitary
  have hdB := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hdA hdB
  dsimp only [dimerTensorUnitary]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hdA, hdB]
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, ← Complex.ofReal_mul]

/-- The conditional recipient angle has the explicit weighted Gamma
moment for the two fixed covariances, divided by its own spherical
radial factor. This applies after conditioning on the original
Gaussian internal and donor samples. -/
theorem dimerRecipient_angular_nat_lintegral {a D K : ℕ} (ha : 0 < a) (hD : 0 < D) (hK : 0 < K)
    (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (k : ℕ) :
    let w (i : Fin (D * K)) :=
      hA.isHermitian.eigenvalues (finProdFinEquiv.symm i).1 *
        hB.isHermitian.eigenvalues (finProdFinEquiv.symm i).2
    (∫⁻ x : Sample (Fin a × (Fin D × Fin K)),
      ENNReal.ofReal (recipientAngle (A ⊗ₖ B) x ^ k) ∂law (Fin a × (Fin D × Fin K))) =
      ENNReal.ofReal ((((D * K : ℕ) : ℝ) ^ k * weightedGammaMoment a w k) /
        ((a * (D * K)).ascFactorial k : ℝ)) := by
  let _ : Nonempty (Fin D × Fin K) := ⟨(⟨0, hD⟩, ⟨0, hK⟩)⟩
  let U := dimerTensorUnitary hA.isHermitian.eigenvectorUnitary hB.isHermitian.eigenvectorUnitary
  let u (i : Fin D × Fin K) := hA.isHermitian.eigenvalues i.1 * hB.isHermitian.eigenvalues i.2
  let v (i : Fin (D * K)) := u (finProdFinEquiv.symm i)
  let am : ℕ := a * (D * K)
  let F := weightedGammaMoment a v k
  let C : ℝ := (am.ascFactorial k : ℕ)
  let R : ℝ := C / (am : ℝ) ^ k
  change _ = ENNReal.ofReal ((((D * K : ℕ) : ℝ) ^ k * F) / C)
  have hRaw := gaussianProbeTrace_diagonal_nat_lintegral ha finProdFinEquiv.symm (A ⊗ₖ B) U u
    (fun i ↦ mul_nonneg (hA.eigenvalues_nonneg i.1) (hB.eigenvalues_nonneg i.2))
    (dimer_kronecker_diagonalize A B hA.isHermitian hB.isHermitian) k
  have ham : 0 < am := Nat.mul_pos ha (Nat.mul_pos hD hK)
  have hamR : (0 : ℝ) < am := by exact_mod_cast ham
  have hC : 0 < C := by
    have h := Nat.ascFactorial_pos (am - 1) k
    rw [show am - 1 + 1 = am by omega] at h
    unfold C
    exact_mod_cast h
  have hR : 0 < R := by unfold R; positivity
  have hL := gaussianWishartRadial_rpow_lintegral (I := Fin D × Fin K) (p := a) (s := (k : ℝ))
    (by simpa only [am, Fintype.card_prod, Fintype.card_fin] using ham)
    (by simpa only [am, Fintype.card_prod, Fintype.card_fin] using add_pos_of_pos_of_nonneg hamR (Nat.cast_nonneg k))
  have hRad :
      (∫⁻ x : Sample (Fin a × (Fin D × Fin K)),
        ENNReal.ofReal (gaussianWishartRadial x ^ k) ∂law (Fin a × (Fin D × Fin K))) = ENNReal.ofReal R := by
    have hG := wishartGammaRatio_eq_ascFactorial (p := a) (D := D * K) ham k
    simp only [wishartGammaRatio] at hG
    simp only [Fintype.card_prod, Fintype.card_fin, Real.rpow_natCast] at hL
    rw [hG, Real.rpow_neg hamR.le, Real.rpow_natCast, inv_mul_eq_div] at hL
    exact hL
  have hFactor := recipientProbe_radial_angle_lintegral ha (A ⊗ₖ B) (hA.kronecker hB) (k : ℝ)
  simp only [Real.rpow_natCast] at hFactor
  rw [hRaw, hRad] at hFactor
  change ENNReal.ofReal (F / (a : ℝ) ^ k) = _ at hFactor
  have hExpected : ENNReal.ofReal (F / (a : ℝ) ^ k) =
      ENNReal.ofReal R * ENNReal.ofReal ((((D * K : ℕ) : ℝ) ^ k * F) / C) := by
    rw [← ENNReal.ofReal_mul hR.le]
    congr 1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hmR : (0 : ℝ) < (D * K : ℕ) := by exact_mod_cast Nat.mul_pos hD hK
    unfold R am
    rw [Nat.cast_mul a, mul_pow]
    field_simp [haR.ne', hmR.ne', hC.ne']
  rw [hExpected] at hFactor
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top).mp hFactor.symm

#print axioms dimerRecipient_angular_nat_lintegral

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
