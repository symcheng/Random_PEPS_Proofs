import QICLean.Algebra.MatrixAux
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.Basic

/-! Operator norm estimates for the finite multilinear contraction of a column. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

private theorem column_monomial_perturbation {S : Type*} (s : Finset S) (A B : S → ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hA : ∀ i ∈ s, ‖A i‖ ≤ 1)
    (hAB : ∀ i ∈ s, ‖B i - A i‖ ≤ u) :
    ‖(∏ i ∈ s, B i) - (∏ i ∈ s, A i)‖ ≤ s.card * 2 ^ s.card * u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let P := ∏ i ∈ s, B i
    let R := ∏ i ∈ s, A i
    have hB (i) (hi : i ∈ insert a s) : ‖B i‖ ≤ 2 := by
      linarith [norm_sub_norm_le (B i) (A i), hA i hi, hAB i hi]
    have hP : ‖P‖ ≤ 2 ^ s.card := (Finset.norm_prod_le s B).trans (by
      simpa only [Finset.prod_const] using
        Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (B i)) (fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))
    have hdiff := ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hAB i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    change ‖B a * P - A a * R‖ ≤ _
    rw [show B a * P - A a * R = (B a - A a) * P + A a * (P - R) by ring]
    calc
      _ ≤ ‖(B a - A a) * P‖ + ‖A a * (P - R)‖ := norm_add_le _ _
      _ ≤ u * 2 ^ s.card + 1 * (s.card * 2 ^ s.card * u) :=
        add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul (hAB a (by simp)) hP (norm_nonneg P) hu))
          ((norm_mul_le _ _).trans
            (mul_le_mul (hA a (by simp)) hdiff (norm_nonneg _) zero_le_one))
      _ = ((s.card : ℝ) + 1) * 2 ^ s.card * u := by ring
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by norm_num)

private theorem matrix_opNorm_le_of_entry {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) {r : ℝ} (hr : 0 ≤ r) (hM : ∀ i j, ‖M i j‖ ≤ r) :
    ‖M‖ ≤ Fintype.card I * Fintype.card J * r := by
  apply Matrix.l2_opNorm_le_of_forall (by positivity)
  intro v
  let y := (EuclideanSpace.equiv I ℂ).symm (M *ᵥ v)
  let x := (EuclideanSpace.equiv J ℂ).symm v
  change ‖y‖ ≤ _
  have hnorm : ‖y‖ ≤ ∑ i, ‖y i‖ := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  refine hnorm.trans ?_
  have hrow (i : I) : ‖y i‖ ≤ Fintype.card J * (r * ‖x‖) := by
    change ‖∑ j, M i j * v j‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : J, r * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hM i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hr
      _ = _ := by simp
  calc
    _ ≤ ∑ _ : I, Fintype.card J * (r * ‖x‖) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = _ := by simp [x, mul_assoc]

/-- For fixed height and virtual dimensions, a column map is a finite sum of monomials,
one monomial per assignment of its internal labels. -/
def finiteColumnMap {S H I J : Type*} [Fintype S] [Fintype H] (A : S → H → I → J → ℂ) :
    Matrix I J ℂ :=
  Matrix.of fun i j ↦ ∑ s, ∏ a, A s a i j

/-- All normalized column insertions can use the same perturbation constant because the
bound depends only on the finite coordinate counts. -/
theorem finiteColumnMap_opNorm_sub_le {S H I J : Type*} [Fintype S] [Fintype H]
    [Fintype I] [Fintype J] [DecidableEq J] (A B : S → H → I → J → ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hA : ∀ s a i j, ‖A s a i j‖ ≤ 1) (hAB : ∀ s a i j, ‖B s a i j - A s a i j‖ ≤ u) :
    ‖finiteColumnMap B - finiteColumnMap A‖ ≤
      Fintype.card I * Fintype.card J * (Fintype.card S * Fintype.card H * 2 ^ Fintype.card H) * u := by
  have hr : (0 : ℝ) ≤ Fintype.card S * Fintype.card H * 2 ^ Fintype.card H * u := by positivity
  have hentry (i j) : ‖(finiteColumnMap B - finiteColumnMap A) i j‖ ≤
      Fintype.card S * Fintype.card H * 2 ^ Fintype.card H * u := by
    change ‖(∑ s, ∏ a, B s a i j) - (∑ s, ∏ a, A s a i j)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : S, (Fintype.card H : ℝ) * 2 ^ Fintype.card H * u := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        simpa only [Finset.card_univ] using column_monomial_perturbation Finset.univ
          (fun a ↦ A s a i j) (fun a ↦ B s a i j) u hu hu₁
          (fun a _ ↦ hA s a i j) (fun a _ ↦ hAB s a i j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  simpa only [mul_assoc] using matrix_opNorm_le_of_entry (finiteColumnMap B - finiteColumnMap A) hr hentry

end PEPSProofs.GaugeGrouping
