import PEPSProofs.ReadoutDeletionEightAngularPositive
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Evaluation of the Schur sector scalars as products of rising
factorials. -/

open Matrix Finset TensorPower PermutationRepresentation

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The scalar of the Wick fixed-point sum on a Schur sector is the
product of the contents (q+j-i) over the boxes of the partition. -/
theorem wishart_fixScalar_eq_content (q : ℕ) :
    ∀ {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))),
      (∀ j, q ≤ j → labelPart l j = 0) →
        fixScalar q l = ∏ j : Fin q, (((q - j.val).ascFactorial (labelPart l j) : ℕ) : ℂ)
  | 0, l, hrows => by
    have hpart : part q l = 0 := funext fun j ↦ labelPart_of_le l (Nat.zero_le j)
    have hm := multiplicity_eq_weylFormula l hrows
    rw [hpart, Partition.weylFormula_zero] at hm
    have hd := dim_eq_hookFormula l
    rw [show Partition.hookFormula (part 0 l) = 1 by simp [Partition.hookFormula, Partition.rowPairs]] at hd
    have hm' : multiplicity (copyPerm (Fin q) 0) l = 1 := by exact_mod_cast hm
    have hd' : l.dim = 1 := by exact_mod_cast hd
    simp [fixScalar, hm', hd', fun j ↦ labelPart_of_le l (Nat.zero_le j)]
  | m + 1, l, hrows => by
    obtain ⟨n, hn⟩ : ∃ n, IrrepLabel.branchMult (firstCopies m) l n ≠ 0 := by
      by_contra! hall
      have hd := IrrepLabel.dim_eq_sum_branchMult (firstCopies m) l
      rw [sum_eq_zero fun n _ ↦ by rw [hall n, zero_mul]] at hd
      exact l.dim_pos.ne' hd
    obtain ⟨i, hi⟩ := exists_branch l n hn
    have hli : labelPart l i = labelPart n i + 1 := by rw [hi, Function.update_self]
    have hIq : i < q := by
      by_contra! h
      rw [hrows i h] at hli
      omega
    let I : Fin q := ⟨i, hIq⟩
    have hrowsn (j : ℕ) (hJq : q ≤ j) : labelPart n j = 0 := by
      have hEq := congrFun hi j
      rwa [Function.update_of_ne (by omega : j ≠ i), hrows j hJq, eq_comm] at hEq
    let f (j : Fin q) : ℂ := ((q - j.val).ascFactorial (labelPart l j) : ℕ)
    let g (j : Fin q) : ℂ := ((q - j.val).ascFactorial (labelPart n j) : ℕ)
    have hRest : ∏ j ∈ (univ : Finset (Fin q)).erase I, f j =
        ∏ j ∈ (univ : Finset (Fin q)).erase I, g j := by
      refine prod_congr rfl fun j hj ↦ ?_
      have hne : (j : ℕ) ≠ i := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
      have heq := congrFun hi j.val
      rw [Function.update_of_ne hne] at heq
      simp only [f, g, heq]
    have hI : f I = ((q : ℂ) + labelPart l i - 1 - i) * g I := by
      simp only [f, g, I, hli, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_sub hIq.le]
      ring
    rw [fixScalar_eq_of_branch hi, wishart_fixScalar_eq_content q n hrowsn]
    change (((q : ℂ) + labelPart l i - 1 - i) * ∏ j, g j) = ∏ j, f j
    rw [← mul_prod_erase _ g (mem_univ I), ← mul_prod_erase _ f (mem_univ I), hI, hRest, mul_assoc]

/-- For a sector with at most (D) rows the content product can be
evaluated using (D) rows even when the column count (q) is larger. -/
theorem wishart_fixScalar_eq_content_of_rows {q D k : ℕ} (hD : D ≤ q)
    (l : IrrepLabel (Equiv.Perm (Fin k))) (hrows : ∀ j, D ≤ j → labelPart l j = 0) :
    fixScalar q l = ∏ j : Fin D, (((q - j.val).ascFactorial (labelPart l j) : ℕ) : ℂ) := by
  rw [wishart_fixScalar_eq_content q l (fun j hj ↦ hrows j (hD.trans hj))]
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ (((q - j).ascFactorial (labelPart l j) : ℕ) : ℂ)) q,
    Fin.prod_univ_eq_prod_range (fun j ↦ (((q - j).ascFactorial (labelPart l j) : ℕ) : ℂ)) D]
  exact (prod_subset (range_subset_range.mpr hD) fun j _ hj ↦ by
    simp [hrows j (by simpa using hj)]).symm

/-- The Gamma shift in the angular moment is the rising factorial of
the complex covariance's number of entries. -/
theorem wishartGammaRatio_eq_ascFactorial {p D : ℕ} (h : 0 < p * D) (k : ℕ) :
    wishartGammaRatio p D k = ((p * D).ascFactorial k : ℝ) := by
  let n := p * D - 1
  have hn : p * D = n + 1 := by unfold n; omega
  unfold wishartGammaRatio
  rw [hn, ← Nat.cast_add, show n + 1 + k = n + k + 1 by omega,
    Nat.cast_succ (n + k), Nat.cast_succ n,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    ← Nat.factorial_mul_ascFactorial, Nat.cast_mul]
  field_simp

end PEPSProofs.ReadoutBorn
