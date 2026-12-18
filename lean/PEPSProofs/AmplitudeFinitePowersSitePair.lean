import PEPSProofs.AmplitudeFinitePowersRadial

/-! The scalar-free site observable and its exact covariance at physical dimension one. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open QICLean.ComplexGaussian ReadoutBorn
open scoped Matrix ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Haar site observable with identity component removed. -/
def fluctuation (x : Row I) : Matrix I I ℂ :=
  (Fintype.card I : ℂ) • normalizedGaussianWishart x - 1

variable [Nonempty I]

theorem fluctuation_mean (i j : I) :
    Integrable (fun x : Row I ↦ fluctuation x i j) (law (Fin 1 × I)) ∧
      (∫ x : Row I, fluctuation x i j ∂law (Fin 1 × I)) = 0 := by
  obtain ⟨hi, he⟩ := direction_mean i j
  simp only [fluctuation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨(hi.const_mul _).sub (integrable_const _), ?_⟩
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, he, integral_const,
    probReal_univ, one_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), sub_self]

theorem fluctuation_pair (i j k l : I) :
    let f := fun x : Row I ↦ fluctuation x i j * fluctuation x k l
    let n : ℂ := Fintype.card I
    let e := (1 : Matrix I I ℂ)
    Integrable f (law (Fin 1 × I)) ∧
      (∫ x, f x ∂law (Fin 1 × I)) = (n * (e i l * e k j) - e i j * e k l) / (n + 1) := by
  intro f n e
  have hf (x : Row I) : f x = n ^ 2 * (normalizedGaussianWishart x i j *
      normalizedGaussianWishart x k l) - e i j * e k l - e i j * fluctuation x k l -
      fluctuation x i j * e k l := by
    simp only [f, n, e, fluctuation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨ha, ha'⟩ := direction_pair i j k l
  obtain ⟨hb, hb'⟩ := fluctuation_mean k l
  obtain ⟨hc, hc'⟩ := fluctuation_mean i j
  have h₁ := ha.const_mul (n ^ 2)
  have h₂ : Integrable (fun x : Row I ↦ n ^ 2 * (normalizedGaussianWishart x i j *
      normalizedGaussianWishart x k l) - e i j * e k l) (law (Fin 1 × I)) := h₁.sub (integrable_const (e i j * e k l))
  have h₃ : Integrable (fun x : Row I ↦ n ^ 2 * (normalizedGaussianWishart x i j *
      normalizedGaussianWishart x k l) - e i j * e k l - e i j * fluctuation x k l)
        (law (Fin 1 × I)) := h₂.sub (hb.const_mul (e i j))
  rw [funext hf]
  refine ⟨h₃.sub (hc.mul_const _), ?_⟩
  rw [integral_sub h₃ (hc.mul_const _), integral_sub h₂ (hb.const_mul _),
    integral_sub h₁ (integrable_const _), integral_const, integral_const_mul, integral_const_mul, integral_mul_const,
    ha', hb', hc', probReal_univ, one_smul]
  have hn : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hn' : (Fintype.card I + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card I)
  unfold n e
  field_simp
  ring

end PEPSProofs.AmplitudeFinitePowers
