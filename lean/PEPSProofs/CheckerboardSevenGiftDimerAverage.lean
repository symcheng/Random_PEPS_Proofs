import PEPSProofs.CheckerboardSevenGiftDimerAverageTable
import PEPSProofs.CheckerboardSevenGiftDimerAverageCycles
import PEPSProofs.CheckerboardSevenGiftDimerAverageBell

/-! Exact spectral averaging of the conditional Gaussian recipient
moments against the independent internal and donor Wishart laws. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal Matrix MatrixOrder ComplexOrder Kronecker

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The normalized Gaussian energy moments after averaging both
independent spectra. The two pairs of dimensions are the internal
and donor column and row counts. -/
def dimerAveragedBellTable (a D b K c k : ℕ) : ℚ :=
  ((dimerBellCycleRows a k).map fun r ↦
    r.2 * dimerWishartTraceTable D b r.1 * dimerWishartTraceTable K c r.1).sum

noncomputable section

/-- The covariance observable for a specific list of cycle lengths. -/
def dimerTraceProduct {D : ℕ} (orders : List ℕ) (A : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (orders.map fun j ↦ (A ^ j).trace.re).prod

/-- The normalized Bell coefficient of the recipient energy at two
fixed covariances. Each cycle tests the two factors separately. -/
def dimerBellTraceValue {D K : ℕ} (a k : ℕ) (A : Matrix (Fin D) (Fin D) ℂ)
    (B : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  ((dimerBellCycleRows a k).map fun r ↦ (r.2 : ℝ) * dimerTraceProduct r.1 A * dimerTraceProduct r.1 B).sum

private theorem list_prod_map_mul {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun i ↦ f i * g i)).prod = (xs.map f).prod * (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ring

theorem dimerBellTraceValue_eq_weightedGammaMoment {D K a : ℕ}
    (ha : 0 < a) (k : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let w (i : Fin (D * K)) := hA.eigenvalues (finProdFinEquiv.symm i).1 *
      hB.eigenvalues (finProdFinEquiv.symm i).2
    dimerBellTraceValue a k A B = weightedGammaMoment a w k / k.factorial := by
  intro w
  rw [weightedGammaMoment_eq_dimerBellCycleRows ha w]
  unfold dimerBellTraceValue dimerTraceProduct
  congr 1
  apply List.map_congr_left
  intro r _
  simp_rw [w, dimerRecipient_tensor_powerSum A B hA hB, list_prod_map_mul]
  rw [mul_assoc]

private theorem dimerNormalizedPSD {D b : ℕ} (x : Sample (Fin b × Fin D)) :
    (normalizedGaussianWishart x).PosSemidef := by
  have h := gaussianProbeMatrix_posSemidef x
  rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
  exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg

private theorem dimerNormalized_trace_le_one {D b : ℕ} (x : Sample (Fin b × Fin D)) :
    (normalizedGaussianWishart x).trace.re ≤ 1 := by
  rw [normalizedGaussianWishart, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rcases eq_or_ne (gaussianProbeMatrix x).trace.re 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

theorem measurable_dimerProbeMatrix_entry {b : ℕ} {I : Type*} [Fintype I] (i j : I) :
    Measurable (fun x : Sample (Fin b × I) ↦ gaussianProbeMatrix x i j) := by
  simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
  fun_prop

theorem measurable_dimerNormalized_entry {b D : ℕ} (i j : Fin D) :
    Measurable (fun x : Sample (Fin b × Fin D) ↦ normalizedGaussianWishart x i j) := by
  have hTrace : Measurable (fun x : Sample (Fin b × Fin D) ↦ (gaussianProbeMatrix x).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun t _ ↦ measurable_dimerProbeMatrix_entry t t)
  simp only [normalizedGaussianWishart, Matrix.smul_apply]
  exact hTrace.inv.smul (measurable_dimerProbeMatrix_entry i j)

private theorem measurable_dimerNormalizedTracePower {D b : ℕ} (n : ℕ) :
    Measurable (fun x : Sample (Fin b × Fin D) ↦ (normalizedGaussianWishart x ^ n).trace.re) := by
  have hPow (n : ℕ) (i j : Fin D) :
      Measurable (fun x : Sample (Fin b × Fin D) ↦ (normalizedGaussianWishart x ^ n) i j) := by
    induction n generalizing i j with
    | zero => simp only [pow_zero]; exact measurable_const
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ fun t _ ↦ (ih i t).mul (measurable_dimerNormalized_entry t j)
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦ hPow n i i)

private theorem measurable_dimerTraceProduct {D b : ℕ} (orders : List ℕ) :
    Measurable (fun x : Sample (Fin b × Fin D) ↦ dimerTraceProduct orders (normalizedGaussianWishart x)) := by
  induction orders with
  | nil => simp only [dimerTraceProduct, List.map_nil, List.prod_nil]; exact measurable_const
  | cons n ns ih => exact (measurable_dimerNormalizedTracePower n).mul ih

/-- Arbitrary positive cycle lists are admitted. The rational result
is the expectation under the native normalized Gaussian covariance. -/
theorem dimerWishartTraceTable_eq_ordered_integral {D b : ℕ} (hD : 0 < D) (hDb : D ≤ b)
    (orders : List ℕ) (hPos : ∀ j ∈ orders, 0 < j) :
    Integrable (fun x : Sample (Fin b × Fin D) ↦ dimerTraceProduct orders (normalizedGaussianWishart x))
      (law (Fin b × Fin D)) ∧
    (∫ x : Sample (Fin b × Fin D), dimerTraceProduct orders (normalizedGaussianWishart x) ∂law (Fin b × Fin D)) =
      (dimerWishartTraceTable D b orders : ℝ) := by
  let σ := dimerOrderedCyclePermutation orders
  have hEq (x : Sample (Fin b × Fin D)) : dimerTraceProduct orders (normalizedGaussianWishart x) =
      wishartPermutationTrace σ (normalizedGaussianWishart x) := by
    rw [wishartPermutationTrace_eq_cycle_prod σ _ (dimerNormalizedPSD x).isHermitian]
    symm
    exact orderedCyclePermutation_prod_cycles orders hPos
      (fun j : ℕ ↦ (normalizedGaussianWishart x ^ j).trace.re)
  have hInt : Integrable (fun x : Sample (Fin b × Fin D) ↦ dimerTraceProduct orders (normalizedGaussianWishart x))
      (law (Fin b × Fin D)) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_dimerTraceProduct orders).aestronglyMeasurable ?_
    apply ae_of_all
    intro x
    rw [hEq, Real.norm_of_nonneg (wishartPermutationTrace_nonneg _ _ (dimerNormalizedPSD x))]
    exact (wishartPermutationTrace_le_trace_pow _ _ (dimerNormalizedPSD x)).trans
      (pow_le_one₀ (Complex.nonneg_iff.mp (dimerNormalizedPSD x).trace_nonneg).1 (dimerNormalized_trace_le_one x))
  refine ⟨hInt, ?_⟩
  have h := dimerWishartTraceTable_eq_integral (D := D) (b := b) hD hDb σ orders rfl
    (orderedCyclePermutation_cycleLengths orders hPos)
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h
  exact (orderedCyclePermutation_prod_cycles orders hPos
    (fun j : ℕ ↦ (normalizedGaussianWishart x ^ j).trace.re)).symm

theorem dimerIntegral_list_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R : Type*} (rows : List R) (g : R → Ω → ℝ)
    (hi : ∀ r ∈ rows, Integrable (g r) μ) :
    Integrable (fun x ↦ (rows.map (fun r ↦ g r x)).sum) μ ∧
      (∫ x, (rows.map (fun r ↦ g r x)).sum ∂μ) =
        (rows.map (fun r ↦ ∫ x, g r x ∂μ)).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hTail, he⟩ := ih (fun q hq ↦ hi q (List.mem_cons_of_mem r hq))
    have hR := hi r (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hR.add hTail, (integral_add hR hTail).trans (congrArg (fun t ↦ (∫ x, g r x ∂μ) + t) he)⟩

/-- Exact spectral averaging of the conditional Gaussian energy
coefficient against both original independent normalized covariance
samples. Every summand is an executable rational table entry. -/
theorem dimerBellTraceValue_eq_native_average {D K b c : ℕ} (hD : 0 < D) (hK : 0 < K) (hDb : D ≤ b)
    (hKc : K ≤ c) (a k : ℕ) :
    let μ := (law (Fin b × Fin D)).prod (law (Fin c × Fin K))
    let f (z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) :=
      dimerBellTraceValue a k (normalizedGaussianWishart z.1) (normalizedGaussianWishart z.2)
    Integrable f μ ∧ (∫ z, f z ∂μ) = (dimerAveragedBellTable a D b K c k : ℝ) := by
  intro μ f
  let rows := dimerBellCycleRows a k
  let g (r : List ℕ × ℚ) (z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) :=
    (r.2 : ℝ) * (dimerTraceProduct r.1 (normalizedGaussianWishart z.1) *
      dimerTraceProduct r.1 (normalizedGaussianWishart z.2))
  have hInt (r : List ℕ × ℚ) (hr : r ∈ rows) : Integrable (g r) μ := by
    have hp := (dimerBellCycleRows_valid a k r hr).2
    exact ((dimerWishartTraceTable_eq_ordered_integral hD hDb r.1 hp).1.mul_prod
      (dimerWishartTraceTable_eq_ordered_integral hK hKc r.1 hp).1).const_mul _
  have hEq (r : List ℕ × ℚ) (hr : r ∈ rows) :
      (∫ z, g r z ∂μ) = (r.2 * dimerWishartTraceTable D b r.1 * dimerWishartTraceTable K c r.1 : ℚ) := by
    have hp := (dimerBellCycleRows_valid a k r hr).2
    unfold g μ
    rw [integral_const_mul,
      integral_prod_mul (fun z : Sample (Fin b × Fin D) ↦ dimerTraceProduct r.1 (normalizedGaussianWishart z))
        (fun z : Sample (Fin c × Fin K) ↦ dimerTraceProduct r.1 (normalizedGaussianWishart z)),
      (dimerWishartTraceTable_eq_ordered_integral hD hDb r.1 hp).2,
      (dimerWishartTraceTable_eq_ordered_integral hK hKc r.1 hp).2]
    push_cast
    ring
  have hMap (z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) :
      f z = (rows.map (fun r ↦ g r z)).sum := by
    unfold f dimerBellTraceValue rows g
    simp only [mul_assoc]
  have hI := dimerIntegral_list_sum μ rows g hInt
  rw [show f = _ from funext hMap]
  refine ⟨hI.1, ?_⟩
  rw [hI.2]
  unfold dimerAveragedBellTable
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left hEq

private theorem weightedGammaMoment_nonneg_of_nonneg {a m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k : ℕ) : 0 ≤ weightedGammaMoment a w k := by
  induction m generalizing k with
  | zero => cases k <;> norm_num [weightedGammaMoment]
  | succ m ih =>
    rw [weightedGammaMoment]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg (hw 0) _) (Nat.cast_nonneg _))
        (ih _ (fun i ↦ hw i.succ) _)) (Nat.cast_nonneg _)

theorem dimerBellTraceValue_nonneg {a D K : ℕ} (ha : 0 < a) (k : ℕ)
    (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ dimerBellTraceValue a k A B := by
  rw [dimerBellTraceValue_eq_weightedGammaMoment ha k A B hA.isHermitian hB.isHermitian]
  exact div_nonneg (weightedGammaMoment_nonneg_of_nonneg _
    (fun i ↦ mul_nonneg (hA.eigenvalues_nonneg (finProdFinEquiv.symm i).1)
      (hB.eigenvalues_nonneg (finProdFinEquiv.symm i).2)) _) (Nat.cast_nonneg _)

/-- The two independent normalized spectra and the recipient after
exact compression of the donated direction. -/
abbrev DimerSpectralSample (a D b K c : ℕ) :=
  (Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) × Sample (Fin a × (Fin D × Fin K))

abbrev dimerSpectralLaw (a D b K c : ℕ) : Measure (DimerSpectralSample a D b K c) :=
  ((law (Fin b × Fin D)).prod (law (Fin c × Fin K))).prod (law (Fin a × (Fin D × Fin K)))

/-- The normalized angular readout of the Gaussian dimer with both
its donor covariance and its full internal covariance. -/
def dimerSpectralAngle {a D b K c : ℕ} (z : DimerSpectralSample a D b K c) : ℝ :=
  recipientAngle (normalizedGaussianWishart z.1.1 ⊗ₖ normalizedGaussianWishart z.1.2) z.2

theorem measurable_dimerSpectralAngle {a D b K c : ℕ} :
    Measurable (dimerSpectralAngle : DimerSpectralSample a D b K c → ℝ) := by
  have hρ (i j : Fin D × Fin K) :
      Measurable (fun z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K) ↦
        (normalizedGaussianWishart z.1 ⊗ₖ normalizedGaussianWishart z.2) i j) := by
    change Measurable (fun z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K) ↦
      normalizedGaussianWishart z.1 i.1 j.1 * normalizedGaussianWishart z.2 i.2 j.2)
    exact ((measurable_dimerNormalized_entry i.1 j.1).comp measurable_fst).mul
      ((measurable_dimerNormalized_entry i.2 j.2).comp measurable_snd)
  have hP :
      Measurable (fun z : DimerSpectralSample a D b K c ↦
        gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ normalizedGaussianWishart z.1.2) z.2) := by
    simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      Finset.measurable_fun_sum _ fun j _ ↦
        ((hρ i j).comp measurable_fst).mul ((measurable_dimerProbeMatrix_entry j i).comp measurable_snd))
  exact (hP.div ((measurable_gaussianProbeTrace 1).comp measurable_snd)).const_mul _

/-- The positive moments of the actual compressed Gaussian dimer
angle are the rational averaged Bell table with its exact radial
normalization. -/
theorem dimerSpectralAngle_nat_lintegral_eq_table {a D b K c : ℕ}
    (ha : 0 < a) (hD : 0 < D) (hDb : D ≤ b) (hK : 0 < K) (hKc : K ≤ c) (k : ℕ) :
    (∫⁻ z : DimerSpectralSample a D b K c, ENNReal.ofReal (dimerSpectralAngle z ^ k)
      ∂dimerSpectralLaw a D b K c) =
      ENNReal.ofReal ((((D * K : ℕ) : ℝ) ^ k * (k.factorial : ℝ) /
        ((a * (D * K)).ascFactorial k : ℝ)) * (dimerAveragedBellTable a D b K c k : ℝ)) := by
  let μ := (law (Fin b × Fin D)).prod (law (Fin c × Fin K))
  let C : ℝ := (((D * K : ℕ) : ℝ) ^ k * (k.factorial : ℝ)) / ((a * (D * K)).ascFactorial k : ℝ)
  let F (z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) :=
    dimerBellTraceValue a k (normalizedGaussianWishart z.1) (normalizedGaussianWishart z.2)
  have hInt := dimerBellTraceValue_eq_native_average hD hK hDb hKc a k
  have hF₀ (z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) : 0 ≤ F z :=
    dimerBellTraceValue_nonneg ha k _ _ (dimerNormalizedPSD z.1) (dimerNormalizedPSD z.2)
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hFactor (z : Sample (Fin b × Fin D) × Sample (Fin c × Fin K)) :
      (∫⁻ x : Sample (Fin a × (Fin D × Fin K)), ENNReal.ofReal (dimerSpectralAngle (z, x) ^ k)
          ∂law (Fin a × (Fin D × Fin K))) = ENNReal.ofReal (C * F z) := by
    let A := normalizedGaussianWishart z.1
    let B := normalizedGaussianWishart z.2
    have hA := dimerNormalizedPSD z.1
    have hB := dimerNormalizedPSD z.2
    have h := dimerRecipient_angular_nat_lintegral ha hD hK A B hA hB k
    change (∫⁻ x : Sample (Fin a × (Fin D × Fin K)), ENNReal.ofReal (recipientAngle (A ⊗ₖ B) x ^ k)
      ∂law (Fin a × (Fin D × Fin K))) = _
    rw [h]
    congr 1
    unfold C F
    rw [dimerBellTraceValue_eq_weightedGammaMoment ha k A B hA.isHermitian hB.isHermitian]
    have hFact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp [hFact]
  have hCInt : Integrable (fun z ↦ C * F z) μ := hInt.1.const_mul _
  rw [lintegral_prod _ (measurable_dimerSpectralAngle.pow_const k).ennreal_ofReal.aemeasurable]
  simp_rw [hFactor]
  rw [← ofReal_integral_eq_lintegral_ofReal hCInt (ae_of_all _ fun z ↦ mul_nonneg hC₀ (hF₀ z)),
    integral_const_mul, hInt.2]

#print axioms dimerWishartTraceTable_eq_ordered_integral
#print axioms dimerBellTraceValue_eq_native_average
#print axioms dimerSpectralAngle_nat_lintegral_eq_table

end

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
