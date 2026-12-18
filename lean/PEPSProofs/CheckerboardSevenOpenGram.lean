import PEPSProofs.CheckerboardSevenOpenSlice

/-! Split one edge at an active Gaussian site or at an identity output. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {I O J B R : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype O] [Fintype B] [Fintype R]

omit [Fintype O] in
theorem gram_by_column (M : Matrix O J ℂ) (N : I → Matrix O J ℂ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (tag : J → I)
    (h : ∀ i o j, (Real.sqrt (w i) : ℂ) * N i o j = if tag j = i then M o j else 0) :
    M * Mᴴ = ∑ i, (w i : ℂ) • (N i * (N i)ᴴ) := by
  ext o p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ (w i : ℂ) * (N i o j * star (N i p j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have eq (i : I) : (w i : ℂ) * (N i o j * star (N i p j)) =
      if tag j = i then M o j * star (M p j) else 0 := by
    have hs : (Real.sqrt (w i) : ℂ) ^ 2 = w i := by exact_mod_cast Real.sq_sqrt (hw i)
    calc
      _ = ((Real.sqrt (w i) : ℂ) * N i o j) * star ((Real.sqrt (w i) : ℂ) * N i p j) := by
        rw [star_mul, show star (Real.sqrt (w i) : ℂ) = (Real.sqrt (w i) : ℂ) by simp]
        linear_combination -(N i o j * star (N i p j)) * hs
      _ = _ := by rw [h, h]; split <;> simp
  simp_rw [eq]
  simp

theorem active_split [DecidableEq O] [DecidableEq J]
    (f : B → I) (M : Input B R → Matrix O J ℂ) (tag : J → I)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1)
    (h : ∀ i o j, (Real.sqrt (weight f ψ i) : ℂ) * M (slice f ψ i) o j =
      if tag j = i then M ψ o j else 0) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ g, readoutInverseEnergy r (‖(M ψ).toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ J)) ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) *
        ∫⁻ g, readoutInverseEnergy r (‖(M (slice f ψ i)).toEuclideanLin g‖ ^ 2)
          ∂stdGaussian (EuclideanSpace ℂ J) :=
  readoutGaussian_inverse_covariance_jensen hr _ _ _ (weight_nonneg f ψ) (weight_sum f hψ)
    (gram_by_column _ _ _ (weight_nonneg f ψ) tag h)

theorem norm_by_row (u : EuclideanSpace ℂ O) (v : I → EuclideanSpace ℂ O)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (tag : O → I)
    (h : ∀ i o, (Real.sqrt (w i) : ℂ) * v i o = if tag o = i then u o else 0) :
    ‖u‖ ^ 2 = ∑ i, w i * ‖v i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i o ↦ w i * ‖v i o‖ ^ 2)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have he (i : I) : w i * ‖v i o‖ ^ 2 = if tag o = i then ‖u o‖ ^ 2 else 0 := by
    have ht := congrArg (fun x : ℂ ↦ ‖x‖ ^ 2) (h i o)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hw i)] at ht
    rw [ht]
    split <;> simp
  simp_rw [he]
  simp

theorem inactive_split (f : B → I) (F : Input B R → EuclideanSpace ℂ O) (tag : O → I)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1)
    (h : ∀ i o, (Real.sqrt (weight f ψ i) : ℂ) * F (slice f ψ i) o =
      if tag o = i then F ψ o else 0) {r : ℝ} (hr : 1 ≤ r) :
    readoutInverseEnergy r (‖F ψ‖ ^ 2) ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) * readoutInverseEnergy r (‖F (slice f ψ i)‖ ^ 2) := by
  rw [norm_by_row (F ψ) (fun i ↦ F (slice f ψ i)) _ (weight_nonneg f ψ) tag h]
  exact readoutInverseEnergy_finset_jensen hr _ _ (weight_nonneg f ψ) (weight_sum f hψ)
    (fun _ ↦ sq_nonneg _)

omit [Fintype I] in
theorem tagged_sum (f : B → I) (ψ : Input B R) (r : R) (t i : I)
    (A : B → ℂ) (hs : ∀ b, f b ≠ t → A b = 0) :
    (Real.sqrt (weight f ψ i) : ℂ) * (∑ b, slice f ψ i (b, r) * A b) =
      if t = i then ∑ b, ψ (b, r) * A b else 0 := by
  rw [Finset.mul_sum]
  refine Eq.trans (b := ∑ b, if t = i then ψ (b, r) * A b else 0) ?_ (by split <;> simp_all)
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, slice_scaled]
  by_cases h : f b = t
  · rw [h]; split <;> simp
  simp [hs b h]

end PEPSProofs.ReadoutBorn.SevenBoundary
