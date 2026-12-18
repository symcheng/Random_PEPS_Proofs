import Mathlib.Analysis.Complex.Basic

/-! Recording a subset of crossing labels keeps the corresponding ket–bra pairs. -/

open scoped BigOperators ComplexConjugate

namespace PEPSProofs.GaugeGrouping

variable {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q] [DecidableEq Q]

/-- The complex ket–bra weights obtained by summing the physical output. -/
def groupedWeight (ψ : I → P → ℂ) (i j : I) : ℂ :=
  ∑ x, ψ i x * conj (ψ j x)

/-- Squared physical norm after retaining a record of the chosen crossing labels. -/
noncomputable def recordedNormSq (ψ : I → P → ℂ) (record : I → Q) : ℝ :=
  ∑ x, ∑ r, ‖∑ i, if record i = r then ψ i x else 0‖ ^ 2

private theorem sum_bucket_normSq (a : I → ℂ) (record : I → Q) :
    (∑ r, ‖∑ i, if record i = r then a i else 0‖ ^ 2) =
      ∑ i, ∑ j, if record i = record j then (a i * conj (a j)).re else 0 := by
  have hexpand (r : Q) :
      ‖∑ i, if record i = r then a i else 0‖ ^ 2 =
        ∑ i, ∑ j, if record i = r ∧ record j = r then (a i * conj (a j)).re else 0 := by
    let b (i : I) := if record i = r then a i else 0
    change ‖∑ i, b i‖ ^ 2 = _
    rw [← Complex.ofReal_re (‖∑ i, b i‖ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj']
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    change Complex.reAddGroupHom _ = _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : record i = r <;> by_cases hj : record j = r <;> simp [b, hi, hj]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : record i = record j
  · rw [ite_eq_left hij, ← hij]
    simp
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro r _
    exact ite_eq_right (fun h ↦ hij (h.1.trans h.2.symm))

/-- Taking the squared norm after recording labels keeps exactly the matching-record pairs. -/
theorem recordedNormSq_eq_sum (ψ : I → P → ℂ) (record : I → Q) :
    recordedNormSq ψ record =
      ∑ i, ∑ j, if record i = record j then (groupedWeight ψ i j).re else 0 := by
  simp only [recordedNormSq, sum_bucket_normSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : record i = record j
  · simp only [ite_eq_left hij, groupedWeight]
    change (∑ x : P, Complex.reAddGroupHom (ψ i x * conj (ψ j x))) =
      Complex.reAddGroupHom (∑ x : P, ψ i x * conj (ψ j x))
    exact (map_sum Complex.reAddGroupHom (fun x ↦ ψ i x * conj (ψ j x)) Finset.univ).symm
  · simp [hij]

/-- Tracing out the records bounds the recorded norm by the real absolute grouped sum. -/
theorem recordedNormSq_le_sum_abs_re (ψ : I → P → ℂ) (record : I → Q) :
    recordedNormSq ψ record ≤ ∑ i, ∑ j, |(groupedWeight ψ i j).re| := by
  rw [recordedNormSq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split
  · exact le_abs_self _
  · exact abs_nonneg _

end PEPSProofs.GaugeGrouping
