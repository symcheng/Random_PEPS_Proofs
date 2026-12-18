import PEPSProofs.CheckerboardRaySpectrum

/-! Spectral inequalities for the normalized tilt in fd:eq:checker6jointgram.
The argument uses weighted variance in place of sorting eigenvalues. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I]

def cbWardDeficit (e : I → ℝ) (t : ℝ) (i : I) :=
  1 - checkerboardRayCovariance e t i

omit [Fintype I] in
theorem cbWard_deficit_range (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    cbWardDeficit e t i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := mul_nonneg ht (he i)
  unfold cbWardDeficit checkerboardRayCovariance
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_right h)),
    sub_le_self _ (by positivity)⟩

omit [Fintype I] in
theorem cbWard_deficit_eq (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    cbWardDeficit e t i = t * (e i - e i * cbWardDeficit e t i) := by
  have hd : 0 < 1 + t * e i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (he i))
  unfold cbWardDeficit checkerboardRayCovariance
  field_simp
  ring

/-- The tilted deficits satisfy q ≤ S L, where L is their mean against
the original eigenvalues. This also covers t = 0 and zero eigenvalues. -/
theorem cbWard_deficit_variance (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let d := cbWardDeficit e t
    (∑ i, d i ^ 2) ≤ (∑ i, d i) * ∑ i, e i * d i := by
  intro d
  let L := ∑ i, e i * d i
  have ha : ∑ i, d i = t * (1 - L) := by
    unfold L
    rw [← hs, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ cbWard_deficit_eq e he ht i
  have hb : ∑ i, d i ^ 2 = t * (L - ∑ i, e i * d i ^ 2) := by
    unfold L
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : d i = t * (e i - e i * d i) := cbWard_deficit_eq e he ht i
    linear_combination d i * hi
  have hv : L ^ 2 ≤ ∑ i, e i * d i ^ 2 := by
    have h : 0 ≤ ∑ i, (e i * d i ^ 2 - 2 * L * (e i * d i) + L ^ 2 * e i) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      nlinarith only [mul_nonneg (he i) (sq_nonneg (d i - L))]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs] at h
    unfold L at *
    linarith
  rw [ha, hb]
  change t * (L - _) ≤ _ * L
  nlinarith only [mul_le_mul_of_nonneg_left hv ht]

theorem cbWard_deficit_purity (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) {t : ℝ} (ht : 0 ≤ t) :
    let d := cbWardDeficit e t
    (∑ i, d i ^ 2) ≤ P * (∑ i, d i) ^ 2 := by
  intro d
  let q := ∑ i, d i ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hp : 0 ≤ P := hP ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hq.eq_or_lt with hz | hq'
  · change q ≤ _
    rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hq'
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e d
  rw [hP] at h
  calc
    _ = q ^ 2 := (pow_two _).symm
    _ ≤ ((∑ i, d i) * ∑ i, e i * d i) ^ 2 :=
      pow_le_pow_left₀ hq (cbWard_deficit_variance e he hs ht) 2
    _ ≤ P * (∑ i, d i) ^ 2 * q := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by unfold q; ring)

/-- Each nonzero eigenvalue occurs on at least m distinct coordinates. -/
def cbWardMultiplicity (e : I → ℝ) (m : ℕ) : Prop :=
  ∀ i, e i ≠ 0 → ∃ u : Fin m ↪ I, ∀ j, e (u j) = e i

omit [Fintype I] in
theorem cbWard_repeated (e : I → ℝ) (m : ℕ) :
    cbWardMultiplicity (fun q : Fin m × I ↦ e q.2) m := by
  intro i _
  exact ⟨⟨fun j ↦ (j, i.2), fun _ _ h ↦ congrArg Prod.fst h⟩, fun _ ↦ rfl⟩

theorem cbWard_deficit_max (e : I → ℝ) {m : ℕ} (hm : 0 < m) (hr : cbWardMultiplicity e m)
    (t : ℝ) (i : I) :
    cbWardDeficit e t i ^ 2 ≤ (∑ j, cbWardDeficit e t j ^ 2) / m := by
  classical
  apply (le_div_iff₀ (by exact_mod_cast hm : 0 < (m : ℝ))).mpr
  by_cases hz : e i = 0
  · have hi : cbWardDeficit e t i = 0 := by simp [cbWardDeficit, checkerboardRayCovariance, hz]
    rw [hi, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  obtain ⟨u, hu⟩ := hr i hz
  calc
    _ = ∑ j : Fin m, cbWardDeficit e t (u j) ^ 2 := by
      simp [cbWardDeficit, checkerboardRayCovariance, hu, mul_comm]
    _ = ∑ j ∈ Finset.univ.image u, cbWardDeficit e t j ^ 2 := by
      rw [Finset.sum_image u.injective.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

def cbWardSize (C : I × I → ℂ) := ∑ a, Complex.normSq (C a)

def cbWardDiag (d : I → ℝ) (C : I × I → ℂ) := ∑ i, d i * Complex.normSq (C (i, i))

theorem cbWard_diag_le (C : I × I → ℂ) :
    (∑ i, Complex.normSq (C (i, i))) ≤ cbWardSize C := by
  rw [cbWardSize, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
    (f := fun j ↦ Complex.normSq (C (i, j))) (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem cbWard_trace_split (C : I × I → ℂ) (hC : (∑ i, C (i, i)) = 0)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Complex.normSq (∑ i, (↑(1 - d i) : ℂ) * C (i, i)) ≤
      2 / 3 * ((∑ i, d i) * cbWardDiag d C) + 1 / 3 * ((∑ i, d i ^ 2) * cbWardSize C) := by
  have h : (∑ i, (↑(1 - d i) : ℂ) * C (i, i)) = -∑ i, (d i : ℂ) * C (i, i) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, Finset.sum_sub_distrib,
      hC, zero_sub]
  rw [h, Complex.normSq_neg, Complex.normSq_eq_norm_sq]
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ : Finset I)
    fun i ↦ (d i : ℂ) * C (i, i)) 2
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd _)] at h₀
  have ha := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (r := fun i ↦ d i * ‖C (i, i)‖) (f := d) (g := fun i ↦ d i * Complex.normSq (C (i, i)))
    (fun i _ ↦ hd i) (fun i _ ↦ mul_nonneg (hd i) (Complex.normSq_nonneg _))
    (fun i _ ↦ by rw [Complex.normSq_eq_norm_sq, mul_pow, pow_two (d i), mul_assoc])
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun i ↦ ‖C (i, i)‖)
  simp_rw [Complex.sq_norm] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_left (cbWard_diag_le C) (by positivity))
  unfold cbWardDiag
  linarith only [h₀, ha, hc]

theorem cbWard_diagonal_loss (C : I × I → ℂ) (d : I → ℝ)
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ a : I × I, (1 - d a.1) * (1 - d a.2) * Complex.normSq (C a)) ≤
      cbWardSize C - 2 * cbWardDiag d C + cbWardDiag (fun i ↦ d i ^ 2) C := by
  have hl : 2 * cbWardDiag d C - cbWardDiag (fun i ↦ d i ^ 2) C ≤
      cbWardSize C - ∑ a : I × I, (1 - d a.1) * (1 - d a.2) * Complex.normSq (C a) := by
    rw [cbWardSize, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    unfold cbWardDiag
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hn (j : I) (_ : j ∈ Finset.univ) :
        0 ≤ Complex.normSq (C (i, j)) - (1 - d i) * (1 - d j) * Complex.normSq (C (i, j)) := by
      apply sub_nonneg.mpr
      exact mul_le_of_le_one_left (Complex.normSq_nonneg _)
        ((mul_le_of_le_one_left (sub_nonneg.mpr (hd j).2) (sub_le_self _ (hd i).1)).trans
          (sub_le_self _ (hd j).1))
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ i))
    exact le_of_eq (by ring)
  linarith only [hl]

def cbWardGram (d : I → ℝ) (C : I × I → ℂ) :=
  (∑ a : I × I, (1 - d a.1) * (1 - d a.2) * Complex.normSq (C a)) +
    Complex.normSq (∑ i, (↑(1 - d i) : ℂ) * C (i, i))

def cbWardGramCoeff (m : ℕ) := (1 + (m : ℝ)⁻¹) / 3

def cbWardGramBoundary (d : I → ℝ) (C : I × I → ℂ) :=
  (3 - ∑ i, d i) * cbWardDiag d C - cbWardDiag (fun i ↦ d i ^ 2) C

/-- Retain the derivative term rather than discarding the diagonal loss.
Only tracelessness is required, so complex probes are allowed. -/
theorem cbWard_gram_bound (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {m : ℕ} (hm : 0 < m)
    (hr : cbWardMultiplicity e m) (C : I × I → ℂ) (hC : (∑ i, C (i, i)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let d := cbWardDeficit e t
    cbWardGram d C ≤ (1 + cbWardGramCoeff m * ∑ i, d i ^ 2) * cbWardSize C -
      2 / 3 * cbWardGramBoundary d C := by
  intro d
  let q := ∑ i, d i ^ 2
  have hd := cbWard_deficit_range e he ht
  have h₁ := cbWard_trace_split C hC d (fun i ↦ (hd i).1)
  have h₂ := cbWard_diagonal_loss C d hd
  have h₃ : cbWardDiag (fun i ↦ d i ^ 2) C ≤ (q / m) * cbWardSize C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (cbWard_diag_le C) (by unfold q; positivity : 0 ≤ q / m))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (cbWard_deficit_max e hm hr t i) (Complex.normSq_nonneg _)
  rw [div_eq_mul_inv] at h₃
  unfold q at h₃
  unfold cbWardGram cbWardGramCoeff cbWardGramBoundary
  linarith only [h₁, h₂, h₃]

open MeasureTheory QICLean.ComplexGaussian
open scoped NNReal

/-- Identify the abstract Gram expression with the actual normalized
Gaussian tilt. The denominator and numerator share all coordinates. -/
theorem cbWard_tilt_gram [DecidableEq I] (e : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (C : I × I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let u : I → ℝ≥0 := fun i ↦ ⟨t * e i, mul_nonneg ht (he i)⟩
    (∫ g, deletionComplexTiltWeight u g * Complex.normSq (deletionRawQuadratic C g) ∂law I) =
      cbWardGram (cbWardDeficit e t) C := by
  intro u
  rw [deletion_tilted_quadratic_exact]
  have hu (i) : (u i : ℝ) = t * e i := rfl
  simp only [cbWardGram, cbWardDeficit, checkerboardRayCovariance, hu, sub_sub_cancel]

end PEPSProofs.ReadoutBorn
