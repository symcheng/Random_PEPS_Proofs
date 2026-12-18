import PEPSProofs.CheckerboardSevenOpenGram

/-! Contraction with a purification, and the terminal one-column estimate. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B O R J X : Type*} [Fintype B] [Fintype O] [Fintype R] [Fintype J]

def vector (A : O → B → ℂ) (ψ : Input B R) : EuclideanSpace ℂ (O × R) :=
  WithLp.toLp 2 fun p ↦ ∑ b, ψ (b, p.2) * A p.1 b

def energy (A : O → B → ℂ) (ψ : Input B R) : ℝ := ‖vector A ψ‖ ^ 2

theorem energy_eq (A : O → B → ℂ) (ψ : Input B R) :
    energy A ψ = ∑ o, ∑ r, ‖∑ b, ψ (b, r) * A o b‖ ^ 2 := by
  rw [energy, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem column_energy (A : O → B → ℂ) {ψ : Input B R} (hψ : ‖ψ‖ = 1)
    (b : B) (hb : ∀ t, live ψ t → t = b) :
    energy A ψ = ∑ o, ‖A o b‖ ^ 2 := by
  have hn : ∑ r, ‖ψ (b, r)‖ ^ 2 = 1 := by
    have ht : ∀ t, t ≠ b → ∀ r, ψ (t, r) = 0 :=
      fun t ht r ↦ by_contra fun h ↦ ht (hb t ⟨r, h⟩)
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, Fintype.sum_prod_type, Finset.sum_eq_single b] at h
    · exact h.symm
    · intro t _ htb
      simp [ht t htb]
    · simp
  rw [energy_eq]
  apply Finset.sum_congr rfl
  intro o _
  have he (r : R) : (∑ t, ψ (t, r) * A o t) = ψ (b, r) * A o b := by
    refine Finset.sum_eq_single b ?_ (by simp)
    intro t _ ht
    rw [show ψ (t, r) = 0 from by_contra (fun h ↦ ht (hb t ⟨r, h⟩)), zero_mul]
  simp_rw [he, norm_mul, mul_pow, ← Finset.sum_mul, hn, one_mul]

omit [Fintype O] [Fintype R] in
theorem measurable_component [MeasurableSpace X] {A : X → O → B → ℂ}
    (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (ψ : Input B R) (o : O) (r : R) :
    Measurable (fun x ↦ ‖∑ b, ψ (b, r) * A x o b‖ ^ 2) := by
  apply Measurable.pow_const
  exact (Finset.measurable_fun_sum _ fun b _ ↦ measurable_const.mul (hA o b)).norm

theorem measurable_inverse [MeasurableSpace X] {A : X → O → B → ℂ}
    (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (ψ : Input B R) (r : ℝ) :
    Measurable (fun x ↦ readoutInverseEnergy r (energy (A x) ψ)) := by
  simp_rw [energy_eq]
  exact (measurable_readoutInverseEnergy _).comp (Finset.measurable_fun_sum _ fun o _ ↦
    Finset.measurable_fun_sum _ fun t _ ↦ measurable_component hA ψ o t)

def linearColumns (T : O → B → J → ℂ) (ψ : Input B R) : Matrix (O × R) J ℂ :=
  fun p j ↦ ∑ b, ψ (b, p.2) * T p.1 b j

omit [Fintype O] [Fintype R] in
theorem vector_linear [DecidableEq J] (T : O → B → J → ℂ) (ψ : Input B R) (g : EuclideanSpace ℂ J)
    {A : O → B → ℂ} (hA : ∀ o b, A o b = ∑ j, T o b j * g j) :
    vector A ψ = (linearColumns T ψ).toEuclideanLin g := by
  ext p
  simp only [vector, PiLp.toLp_apply, hA, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, linearColumns, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem active_integral {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    [MeasurableSpace X] {μ : Measure X} (f : B → I) (tag : J → I)
    (T : O → B → J → ℂ) (hs : ∀ o b j, f b ≠ tag j → T o b j = 0)
    {A : X → O → B → ℂ} {g : X → EuclideanSpace ℂ J}
    (hg : MeasurePreserving g μ (stdGaussian _))
    (he : ∀ x o b, A x o b = ∑ j, T o b j * g x j)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, readoutInverseEnergy r (energy (A x) ψ) ∂μ) ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) *
        ∫⁻ x, readoutInverseEnergy r (energy (A x) (slice f ψ i)) ∂μ := by
  classical
  have eq (φ : Input B R) :
      (∫⁻ x, readoutInverseEnergy r (energy (A x) φ) ∂μ) =
        ∫⁻ y, readoutInverseEnergy r (‖(linearColumns T φ).toEuclideanLin y‖ ^ 2)
          ∂stdGaussian (EuclideanSpace ℂ J) := by
    have hm : Measurable (fun y ↦ readoutInverseEnergy r
        (‖(linearColumns T φ).toEuclideanLin y‖ ^ 2)) :=
      (measurable_readoutInverseEnergy r).comp
        (((linearColumns T φ).toEuclideanLin.continuous_of_finiteDimensional.norm.pow 2).measurable)
    refine Eq.trans ?_ (hg.lintegral_comp hm)
    exact lintegral_congr fun x ↦ by rw [energy, vector_linear T φ (g x) (he x)]
  simp_rw [eq]
  exact active_split f (linearColumns T) tag hψ
    (fun i p j ↦ tagged_sum f ψ p.2 (tag j) i (fun b ↦ T p.1 b j) (fun b ↦ hs p.1 b j)) hr

theorem inactive_bound {I : Type*} [Fintype I] [DecidableEq I]
    (f : B → I) (tag : O → I) (A : O → B → ℂ) (hs : ∀ o b, f b ≠ tag o → A o b = 0)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    readoutInverseEnergy r (energy A ψ) ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) * readoutInverseEnergy r (energy A (slice f ψ i)) := by
  exact inactive_split f (vector A) (fun p ↦ tag p.1) hψ
    (fun i p ↦ tagged_sum f ψ p.2 (tag p.1) i (A p.1) (hs p.1)) hr

end PEPSProofs.ReadoutBorn.SevenBoundary
