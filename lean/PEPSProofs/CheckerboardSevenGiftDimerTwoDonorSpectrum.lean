import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorLaw
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorReindex

/-! Positive moments of the actual two-donor angle use the same Bell
cycle weights as a single-donor angle, testing one white and two
independent donated spectra. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Two independent rank-two gifts at dimension D. The original
seven-dimensional callers use the default argument. -/
def twoDonorDimerAveragedBellTable (a b k : ℕ) (D : ℕ := 7) : ℚ :=
  ((dimerBellCycleRows a k).map fun r ↦ r.2 * dimerWishartTraceTable D b r.1 *
    dimerWishartTraceTable 2 D r.1 * dimerWishartTraceTable 2 D r.1).sum

noncomputable section

private def donorPairMatrix (B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexRingEquiv ℂ finProdFinEquiv (B ⊗ₖ C)

private theorem donorPairMatrix_psd {B C : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (donorPairMatrix B C).PosSemidef :=
  (Matrix.posSemidef_submatrix_equiv finProdFinEquiv.symm).mpr (hB.kronecker hC)

private theorem donorPair_pow (B C : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    (B ⊗ₖ C) ^ n = (B ^ n) ⊗ₖ (C ^ n) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]

private theorem donorTrace_im_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A.trace.im = 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.trace.im) hA.eq
  change Aᴴ.trace.im = A.trace.im at h
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im] at h
  linarith

private theorem donorPair_trace_power {B C : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.IsHermitian) (n : ℕ) :
    ((donorPairMatrix B C) ^ n).trace.re = (B ^ n).trace.re * (C ^ n).trace.re := by
  have hTrace (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (Matrix.reindexRingEquiv ℂ (finProdFinEquiv (m := 2) (n := 2)) M).trace = M.trace :=
    (finProdFinEquiv (m := 2) (n := 2)).symm.sum_comp (fun i ↦ M i i)
  rw [donorPairMatrix, ← map_pow, hTrace, donorPair_pow, Matrix.trace_kronecker, Complex.mul_re,
    donorTrace_im_zero (hB.pow n), zero_mul, sub_zero]

private theorem donorPair_traceProduct {B C : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.IsHermitian) (orders : List ℕ) :
    dimerTraceProduct orders (donorPairMatrix B C) = dimerTraceProduct orders B * dimerTraceProduct orders C := by
  induction orders with
  | nil => simp [dimerTraceProduct]
  | cons n ns ih =>
    simp only [dimerTraceProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [donorPair_trace_power hB, ih]
    ring

abbrev PairedDimerDraw (D b : ℕ) :=
  Sample (Fin b × Fin D) × Sample (Fin D × Fin 2) × Sample (Fin D × Fin 2)

abbrev pairedDimerLaw (D b : ℕ) : Measure (PairedDimerDraw D b) :=
  (law (Fin b × Fin D)).prod ((law (Fin D × Fin 2)).prod (law (Fin D × Fin 2)))

def pairedDimerBellValue {D b : ℕ} (a k : ℕ) (y : PairedDimerDraw D b) : ℝ :=
  dimerBellTraceValue a k (normalizedGaussianWishart y.1)
    (donorPairMatrix (normalizedGaussianWishart y.2.1) (normalizedGaussianWishart y.2.2))

theorem pairedDimerBellValue_nonneg {a D b : ℕ} (ha : 0 < a) (k : ℕ) (y : PairedDimerDraw D b) :
    0 ≤ pairedDimerBellValue a k y := by
  exact dimerBellTraceValue_nonneg ha k _ _ (normalizedGaussianWishart_posSemidef y.1)
    (donorPairMatrix_psd (normalizedGaussianWishart_posSemidef y.2.1)
      (normalizedGaussianWishart_posSemidef y.2.2))

theorem integral_pairedDimerBellValue {a D b : ℕ} (hD : 2 ≤ D) (hb : D ≤ b) (k : ℕ) :
    Integrable (pairedDimerBellValue (D := D) (b := b) a k) (pairedDimerLaw D b) ∧
      (∫ y, pairedDimerBellValue a k y ∂pairedDimerLaw D b) = (twoDonorDimerAveragedBellTable a b k D : ℝ) := by
  let rows := dimerBellCycleRows a k
  let H (r : List ℕ × ℚ) (y : PairedDimerDraw D b) :=
    (r.2 : ℝ) * (dimerTraceProduct r.1 (normalizedGaussianWishart y.1) *
      (dimerTraceProduct r.1 (normalizedGaussianWishart y.2.1) * dimerTraceProduct r.1 (normalizedGaussianWishart y.2.2)))
  have hIntegrable (r : List ℕ × ℚ) (hr : r ∈ rows) : Integrable (H r) (pairedDimerLaw D b) := by
    have hp := (dimerBellCycleRows_valid a k r hr).2
    have hw := (dimerWishartTraceTable_eq_ordered_integral (by omega : 0 < D) hb r.1 hp).1
    have hd := (dimerWishartTraceTable_eq_ordered_integral (D := 2) (b := D) (by decide) hD r.1 hp).1
    exact (hw.mul_prod (hd.mul_prod hd)).const_mul _
  have hEq (r : List ℕ × ℚ) (hr : r ∈ rows) :
      (∫ y, H r y ∂pairedDimerLaw D b) =
        (r.2 * dimerWishartTraceTable D b r.1 * dimerWishartTraceTable 2 D r.1 * dimerWishartTraceTable 2 D r.1 : ℚ) := by
    have hp := (dimerBellCycleRows_valid a k r hr).2
    let fw (w : Sample (Fin b × Fin D)) := dimerTraceProduct r.1 (normalizedGaussianWishart w)
    let fd (d : Sample (Fin D × Fin 2)) := dimerTraceProduct r.1 (normalizedGaussianWishart d)
    change (∫ y, (r.2 : ℝ) * (fw y.1 * (fd y.2.1 * fd y.2.2)) ∂pairedDimerLaw D b) = _
    rw [integral_const_mul, integral_prod_mul fw (fun z : Sample (Fin D × Fin 2) × Sample (Fin D × Fin 2) ↦ fd z.1 * fd z.2),
      integral_prod_mul fd fd]
    have hw : (∫ w, fw w ∂law (Fin b × Fin D)) = (dimerWishartTraceTable D b r.1 : ℝ) :=
      (dimerWishartTraceTable_eq_ordered_integral (by omega : 0 < D) hb r.1 hp).2
    have hd : (∫ d, fd d ∂law (Fin D × Fin 2)) = (dimerWishartTraceTable 2 D r.1 : ℝ) :=
      (dimerWishartTraceTable_eq_ordered_integral (by decide) hD r.1 hp).2
    rw [hw, hd]
    push_cast
    ring
  have hAsSum (y : PairedDimerDraw D b) :
      pairedDimerBellValue a k y = (rows.map fun r ↦ H r y).sum := by
    unfold pairedDimerBellValue dimerBellTraceValue rows H
    congr 1
    apply List.map_congr_left
    intro r _
    rw [donorPair_traceProduct (normalizedGaussianWishart_posSemidef y.2.1).isHermitian]
    ring
  rw [show pairedDimerBellValue (D := D) (b := b) a k = _ from funext hAsSum]
  have hL := dimerIntegral_list_sum (pairedDimerLaw D b) rows H hIntegrable
  refine ⟨hL.1, hL.2.trans ?_⟩
  unfold twoDonorDimerAveragedBellTable
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left hEq

/-- Integrate out the recipient at fixed white and donor covariances,
with the pair of binary gift indices already flattened. -/
theorem pairedDimerRecipient_lintegral {a D b : ℕ} (ha : 0 < a) (hD : 0 < D) (k : ℕ)
    (y : PairedDimerDraw D b) :
    (∫⁻ x, ENNReal.ofReal (recipientAngle (normalizedGaussianWishart y.1 ⊗ₖ
      donorPairMatrix (normalizedGaussianWishart y.2.1) (normalizedGaussianWishart y.2.2)) x ^ k)
      ∂law (Fin a × (Fin D × Fin 4))) =
      ENNReal.ofReal (((D * 4 : ℕ) : ℝ) ^ k * (k.factorial : ℝ) /
        ((a * (D * 4)).ascFactorial k : ℝ) * pairedDimerBellValue a k y) := by
  let A := normalizedGaussianWishart y.1
  let B := donorPairMatrix (normalizedGaussianWishart y.2.1) (normalizedGaussianWishart y.2.2)
  have hA := normalizedGaussianWishart_posSemidef y.1
  have hB := donorPairMatrix_psd (normalizedGaussianWishart_posSemidef y.2.1)
    (normalizedGaussianWishart_posSemidef y.2.2)
  rw [dimerRecipient_angular_nat_lintegral ha hD (by decide) A B hA hB k]
  congr 1
  unfold pairedDimerBellValue
  rw [dimerBellTraceValue_eq_weightedGammaMoment ha k A B hA.isHermitian hB.isHermitian]
  have hFact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp [hFact]

theorem pairedDimerBellValue_lintegral {a D b : ℕ} (ha : 0 < a) (hD : 2 ≤ D) (hb : D ≤ b)
    (k : ℕ) (W : ℝ) (hW : 0 ≤ W) :
    (∫⁻ y, ENNReal.ofReal (W * pairedDimerBellValue a k y) ∂pairedDimerLaw D b) =
      ENNReal.ofReal (W * (twoDonorDimerAveragedBellTable a b k D : ℝ)) := by
  have hInt := integral_pairedDimerBellValue (a := a) hD hb k
  have hNonneg : ∀ᵐ y ∂pairedDimerLaw D b, 0 ≤ W * pairedDimerBellValue a k y :=
    ae_of_all _ fun y ↦ mul_nonneg hW (pairedDimerBellValue_nonneg ha k y)
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.1.const_mul _) hNonneg, integral_const_mul, hInt.2]

theorem twoDonorDimerSpectralAngle_nat_lintegral_eq_table {a b : ℕ}
    (ha : 0 < a) (hb : 7 ≤ b) (k : ℕ) :
    (∫⁻ z : TwoDonorDimerDraw a b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ k)
      ∂twoDonorDimerLaw a b) =
      ENNReal.ofReal ((28 : ℝ) ^ k * (k.factorial : ℝ) / ((a * 28).ascFactorial k : ℝ) *
        (twoDonorDimerAveragedBellTable a b k : ℝ)) := by
  let W : ℝ := (28 : ℝ) ^ k * (k.factorial : ℝ) / ((a * 28).ascFactorial k : ℝ)
  let F := pairedDimerBellValue (D := 7) (b := b) a k
  have hW : 0 ≤ W := by unfold W; positivity
  have hFactor (y : TwoDonorCovarianceDraw b) :
      (∫⁻ x : Sample (Fin a × (Fin 7 × (Fin 2 × Fin 2))),
          ENNReal.ofReal (twoDonorDimerSpectralAngle (y, x) ^ k) ∂law (Fin a × (Fin 7 × (Fin 2 × Fin 2)))) =
        ENNReal.ofReal (W * F y) := by
    let e : Fin 7 × (Fin 2 × Fin 2) ≃ Fin 7 × Fin 4 := (Equiv.refl _).prodCongr finProdFinEquiv
    let f (t : ℝ) := ENNReal.ofReal (t ^ k)
    have hf : Measurable f := (measurable_id'.pow_const _).ennreal_ofReal
    change (∫⁻ x, f (recipientAngle (twoDonorDimerSpectralDensity y) x) ∂law (Fin a × (Fin 7 × (Fin 2 × Fin 2)))) = _
    rw [recipientAngle_reindex_lintegral e (twoDonorDimerSpectralDensity y) f hf]
    simpa only [Nat.reduceMul, Nat.cast_ofNat] using!
      (pairedDimerRecipient_lintegral (D := 7) (b := b) ha (by decide) k y)
  rw [lintegral_prod _ (measurable_twoDonorDimerSpectralAngle.pow_const k).ennreal_ofReal.aemeasurable]
  simp_rw [hFactor]
  exact pairedDimerBellValue_lintegral ha (by decide : 2 ≤ 7) hb k W hW

#print axioms twoDonorDimerSpectralAngle_nat_lintegral_eq_table

end

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
