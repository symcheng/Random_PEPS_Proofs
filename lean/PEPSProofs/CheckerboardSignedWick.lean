import PEPSProofs.CheckerboardDeletionRectangular
import PEPSProofs.GaussianDeletionMatrix
import QICLean.Algebra.TupleEquiv
import QICLean.Algebra.MatrixTracePairing

/-! The signed cubic Wick identity for one normalized Gaussian row channel. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def forwardWickCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def pairedWickCycle : Equiv.Perm (Fin 3) := Equiv.swap 1 2

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

private def rawRowPair (r s : Fin k) (i j : I) (g : Sample (Fin k × I)) : ℂ :=
  coordinate (r, i) g * conj (coordinate (s, j) g)

private def mixedRowPair (l : Fin 3) (r s : Fin k) (i j : I) (g : Sample (Fin k × I)) : ℂ :=
  if l = 0 then rawRowPair r s i j g else wickCenteredPair (r, i) (s, j) g

private theorem mixedRowPair_integrable (r s : Fin 3 → Fin k) (i j : Fin 3 → I) :
    Integrable (fun g ↦ ∏ l, mixedRowPair l (r l) (s l) (i l) (j l) g) (law (Fin k × I)) := by
  let a (l : Fin 3) := (r l, i l)
  let b (l : Fin 3) := (s l, j l)
  have h (g : Sample (Fin k × I)) :
      (∏ l, mixedRowPair l (r l) (s l) (i l) (j l) g) =
        (∏ l, wickCenteredPair (a l) (b l) g) +
        wickDelta (a 0) (b 0) * ∏ l : Fin 2, wickCenteredPair (a l.succ) (b l.succ) g := by
    simp only [Fin.prod_univ_three, Fin.prod_univ_two, mixedRowPair, rawRowPair, a, b,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 2).succ = (1 : Fin 3) from rfl, show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      ite_true, ite_false, wickCenteredPair]
    ring
  simp_rw [h]
  exact (wickCenteredProduct_integrable a b).add
    ((wickCenteredProduct_integrable (fun l : Fin 2 ↦ a l.succ)
      (fun l : Fin 2 ↦ b l.succ)).const_mul _)

private theorem mixedRowPair_moment (r s : Fin 3 → Fin k) (i j : Fin 3 → I) :
    let a (l : Fin 3) := (r l, i l)
    let b (l : Fin 3) := (s l, j l)
    (∫ g, ∏ l, mixedRowPair l (r l) (s l) (i l) (j l) g ∂law (Fin k × I)) =
      wickMatchingWeight a b forwardWickCycle + wickMatchingWeight a b forwardWickCycle⁻¹ +
        wickMatchingWeight a b pairedWickCycle := by
  intro a b
  have hthird : wickDelta (a 0) (b 0) *
      wickMatchingWeight (fun l : Fin 2 ↦ a l.succ) (fun l : Fin 2 ↦ b l.succ) (Equiv.swap 0 1) =
        wickMatchingWeight a b pairedWickCycle := by
    simp only [wickMatchingWeight, Fin.prod_univ_two, Fin.prod_univ_three, pairedWickCycle,
      show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
      show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide,
      show (0 : Fin 2).succ = (1 : Fin 3) from rfl, show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      mul_assoc]
  have h := checkerboard_mixedWick_threePairs a b
  change _ = wickMatchingWeight a b forwardWickCycle + wickMatchingWeight a b forwardWickCycle⁻¹ +
    _ at h
  rw [hthird] at h
  simpa only [Fin.prod_univ_three, mixedRowPair, rawRowPair, a, b,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_true, ite_false] using h


private def inputCycleWeight (A : Fin 3 → Matrix I I ℂ) (π : Equiv.Perm (Fin 3)) : ℂ :=
  ∑ i : Fin 3 → I, ∏ l, A l (i l) (i (π⁻¹ l))

private def rowCycleIndicator (r s : Fin 3 → Fin k) (π : Equiv.Perm (Fin 3)) : ℂ :=
  if ∀ l, s (π l) = r l then 1 else 0

private theorem sum_wickMatchingWeight (A : Fin 3 → Matrix I I ℂ) (r s : Fin 3 → Fin k)
    (π : Equiv.Perm (Fin 3)) :
    (∑ q : Fin 3 → I × I, (∏ l, A l (q l).1 (q l).2) *
      wickMatchingWeight (fun l ↦ (r l, (q l).1)) (fun l ↦ (s l, (q l).2)) π) =
      rowCycleIndicator r s π * inputCycleWeight A π := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ ↦ I) (fun _ ↦ I)
  let f (q : Fin 3 → I × I) :=
    (∏ l, A l (q l).1 (q l).2) *
      wickMatchingWeight (fun l ↦ (r l, (q l).1)) (fun l ↦ (s l, (q l).2)) π
  change (∑ q, f q) = _
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  have heq (i j : Fin 3 → I) :
      (∀ l, (s (π l), j (π l)) = (r l, i l)) ↔
        (∀ l, s (π l) = r l) ∧ j = fun l ↦ i (π⁻¹ l) := by
    simp only [Prod.mk.injEq, forall_and]
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨hr, ?_⟩
      funext l
      simpa using h (π⁻¹ l)
    · rintro ⟨hr, h⟩
      refine ⟨hr, fun l ↦ ?_⟩
      rw [h]
      simp
  change (∑ i : Fin 3 → I, ∑ j : Fin 3 → I, (∏ l, A l (i l) (j l)) *
    wickMatchingWeight (fun l ↦ (r l, i l)) (fun l ↦ (s l, j l)) π) = _
  simp only [wickMatchingWeight_eq_ite, heq]
  by_cases hr : ∀ l, s (π l) = r l
  · simp [rowCycleIndicator, hr, inputCycleWeight, mul_ite]
  · simp [rowCycleIndicator, hr]

private def mixedRowForm (l : Fin 3) (M : Matrix I I ℂ)
    (r s : Fin k) (g : Sample (Fin k × I)) : ℂ :=
  ∑ ij : I × I, M ij.1 ij.2 * mixedRowPair l r s ij.1 ij.2 g

private theorem mixedRowForm_expand (A : Fin 3 → Matrix I I ℂ) (r s : Fin 3 → Fin k)
    (g : Sample (Fin k × I)) :
    (∏ l, mixedRowForm l (A l) (r l) (s l) g) =
      ∑ q : Fin 3 → I × I,
        (∏ l, A l (q l).1 (q l).2) * ∏ l, mixedRowPair l (r l) (s l) (q l).1 (q l).2 g := by
  classical
  simpa only [mixedRowForm, Fintype.piFinset_univ, Finset.prod_mul_distrib] using
    (Finset.prod_univ_sum (fun _ : Fin 3 ↦ (Finset.univ : Finset (I × I)))
      (fun l ij ↦ A l ij.1 ij.2 * mixedRowPair l (r l) (s l) ij.1 ij.2 g))

private theorem mixedRowForm_integrable (A : Fin 3 → Matrix I I ℂ) (r s : Fin 3 → Fin k) :
    Integrable (fun g ↦ ∏ l, mixedRowForm l (A l) (r l) (s l) g) (law (Fin k × I)) := by
  simp_rw [mixedRowForm_expand A r s]
  exact integrable_finsetSum _ fun q _ ↦ (mixedRowPair_integrable r s
    (fun l ↦ (q l).1) (fun l ↦ (q l).2)).const_mul _

private theorem mixedRowForm_moment (A : Fin 3 → Matrix I I ℂ) (r s : Fin 3 → Fin k) :
    (∫ g, ∏ l, mixedRowForm l (A l) (r l) (s l) g ∂law (Fin k × I)) =
      rowCycleIndicator r s forwardWickCycle * inputCycleWeight A forwardWickCycle +
      rowCycleIndicator r s forwardWickCycle⁻¹ * inputCycleWeight A forwardWickCycle⁻¹ +
      rowCycleIndicator r s pairedWickCycle * inputCycleWeight A pairedWickCycle := by
  simp_rw [mixedRowForm_expand A r s]
  rw [integral_finsetSum _ (fun q _ ↦ (mixedRowPair_integrable r s
    (fun l ↦ (q l).1) (fun l ↦ (q l).2)).const_mul _)]
  simp_rw [integral_const_mul, mixedRowPair_moment, mul_add, Finset.sum_add_distrib, sum_wickMatchingWeight]

private theorem sum_three_functions {T : Type*} [Fintype T] (f : (Fin 3 → T) → ℂ) :
    ∑ x, f x = ∑ i : T, ∑ j : T, ∑ l : T, f ![i, j, l] := by
  rw [← (finThreeArrowEquiv T).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, finThreeArrowEquiv_symm_apply]

omit [DecidableEq I] in
private theorem inputCycleWeight_forward (A₀ A B : Matrix I I ℂ) :
    inputCycleWeight ![A₀, A, B] forwardWickCycle = (A * A₀ * B).trace := by
  rw [← Matrix.trace_mul_cycle A₀ B A]
  simp only [inputCycleWeight, sum_three_functions, Fin.prod_univ_three,
    show forwardWickCycle⁻¹ (0 : Fin 3) = 2 by decide,
    show forwardWickCycle⁻¹ (1 : Fin 3) = 0 by decide,
    show forwardWickCycle⁻¹ (2 : Fin 3) = 1 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ by simp; ring

omit [DecidableEq I] in
private theorem inputCycleWeight_backward (A₀ A B : Matrix I I ℂ) :
    inputCycleWeight ![A₀, A, B] forwardWickCycle⁻¹ = (A * B * A₀).trace := by
  rw [Matrix.trace_mul_comm (A * B) A₀]
  simp only [inputCycleWeight, sum_three_functions, Fin.prod_univ_three, inv_inv,
    show forwardWickCycle (0 : Fin 3) = 1 by decide,
    show forwardWickCycle (1 : Fin 3) = 2 by decide,
    show forwardWickCycle (2 : Fin 3) = 0 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ by simp [mul_assoc]

omit [DecidableEq I] in
private theorem inputCycleWeight_paired (A₀ A B : Matrix I I ℂ) :
    inputCycleWeight ![A₀, A, B] pairedWickCycle = A₀.trace * (A * B).trace := by
  simp only [inputCycleWeight, sum_three_functions, Fin.prod_univ_three,
    show pairedWickCycle⁻¹ (0 : Fin 3) = 0 by decide,
    show pairedWickCycle⁻¹ (1 : Fin 3) = 2 by decide,
    show pairedWickCycle⁻¹ (2 : Fin 3) = 1 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by simp; ring

omit [DecidableEq I] in
private def unnormalizedRowOutput (A : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    Matrix (Fin k) (Fin k) ℂ :=
  deletionGaussianRows g * A * (deletionGaussianRows g)ᴴ

omit [DecidableEq I] in
private def centeredRowOutput (A : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    Matrix (Fin k) (Fin k) ℂ :=
  unnormalizedRowOutput A g - A.trace • 1

private theorem mixedRowForm_zero (A : Matrix I I ℂ) (r s : Fin k) (g : Sample (Fin k × I)) :
    mixedRowForm 0 A r s g = unnormalizedRowOutput A g r s := by
  simp only [mixedRowForm, mixedRowPair, ite_true, rawRowPair, unnormalizedRowOutput,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply, deletionGaussianRows,
    Complex.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem mixedRowForm_centered (l : Fin 3) (hl : l ≠ 0)
    (A : Matrix I I ℂ) (r s : Fin k) (g : Sample (Fin k × I)) :
    mixedRowForm l A r s g = centeredRowOutput A g r s := by
  have hMean :
      (∑ ij : I × I, A ij.1 ij.2 * wickDelta (r, ij.1) (s, ij.2)) = (A.trace • (1 : Matrix (Fin k) (Fin k) ℂ)) r s := by
    by_cases hr : s = r
    · subst s
      simp [wickDelta, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', Matrix.trace,
        smul_eq_mul]
    · simp [wickDelta, hr, Ne.symm hr]
  unfold mixedRowForm centeredRowOutput
  simp only [mixedRowPair, hl, ite_false, wickCenteredPair, mul_sub, Finset.sum_sub_distrib, hMean,
    Matrix.sub_apply]
  rw [← mixedRowForm_zero]
  rfl

private theorem forall_three_rows (P : Fin 3 → Prop) :
    (∀ l, P l) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩ l
    fin_cases l <;> assumption

private theorem rowTriple_integrable (A₀ A B : Matrix I I ℂ) (l r s t u : Fin k) :
    Integrable (fun g ↦ unnormalizedRowOutput A₀ g l l *
      centeredRowOutput A g r s * centeredRowOutput B g t u) (law (Fin k × I)) := by
  simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mixedRowForm_zero,
    mixedRowForm_centered 1 (by decide), mixedRowForm_centered 2 (by decide)]
    using mixedRowForm_integrable ![A₀, A, B] ![l, r, t] ![l, s, u]

private theorem rowTriple_moment (A₀ A B : Matrix I I ℂ) (l r s t u : Fin k) :
    (∫ g, unnormalizedRowOutput A₀ g l l * centeredRowOutput A g r s *
      centeredRowOutput B g t u ∂law (Fin k × I)) =
      (if s = l ∧ u = r ∧ l = t then (A * A₀ * B).trace else 0) +
      (if u = l ∧ l = r ∧ s = t then (A * B * A₀).trace else 0) +
      (if u = r ∧ s = t then A₀.trace * (A * B).trace else 0) := by
  have h := mixedRowForm_moment ![A₀, A, B] ![l, r, t] ![l, s, u]
  simp only [inputCycleWeight_forward, inputCycleWeight_backward, inputCycleWeight_paired,
    rowCycleIndicator, forall_three_rows] at h
  simp only [show forwardWickCycle (0 : Fin 3) = 1 by decide,
    show forwardWickCycle (1 : Fin 3) = 2 by decide,
    show forwardWickCycle (2 : Fin 3) = 0 by decide,
    show forwardWickCycle⁻¹ (0 : Fin 3) = 2 by decide,
    show forwardWickCycle⁻¹ (1 : Fin 3) = 0 by decide,
    show forwardWickCycle⁻¹ (2 : Fin 3) = 1 by decide,
    show pairedWickCycle (0 : Fin 3) = 0 by decide,
    show pairedWickCycle (1 : Fin 3) = 2 by decide,
    show pairedWickCycle (2 : Fin 3) = 1 by decide, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    mixedRowForm_zero, mixedRowForm_centered 1 (by decide), mixedRowForm_centered 2 (by decide),
    true_and, ite_mul, one_mul, zero_mul, ← mul_assoc] at h
  exact h

private theorem trace_rowSums_integral (A₀ A B : Matrix I I ℂ)
    (a b c d : Fin k → Fin k → Fin k) :
    let F (r s : Fin k) (g : Sample (Fin k × I)) :=
      centeredRowOutput A g (a r s) (b r s) * centeredRowOutput B g (c r s) (d r s)
    let E (g : Sample (Fin k × I)) := (unnormalizedRowOutput A₀ g).trace * ∑ r, ∑ s, F r s g
    Integrable E (law (Fin k × I)) ∧
      (∫ g, E g ∂law (Fin k × I)) =
        ∑ r : Fin k, ∑ s : Fin k, ∑ l : Fin k,
          ∫ g, unnormalizedRowOutput A₀ g l l * centeredRowOutput A g (a r s) (b r s) *
            centeredRowOutput B g (c r s) (d r s) ∂law (Fin k × I) := by
  intro F E
  let f (r s l : Fin k) (g : Sample (Fin k × I)) :=
    unnormalizedRowOutput A₀ g l l * centeredRowOutput A g (a r s) (b r s) *
      centeredRowOutput B g (c r s) (d r s)
  have hf (r s l : Fin k) : Integrable (f r s l) (law (Fin k × I)) := rowTriple_integrable _ _ _ _ _ _ _ _
  have heq (g : Sample (Fin k × I)) : E g = ∑ r, ∑ s, ∑ l, f r s l g := by
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, F, f, mul_assoc]
  rw [show E = fun g ↦ ∑ r, ∑ s, ∑ l, f r s l g from funext heq]
  refine ⟨integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    integrable_finsetSum _ fun l _ ↦ hf r s l, ?_⟩
  change _ = ∑ r, ∑ s, ∑ l, ∫ g, f r s l g ∂law (Fin k × I)
  simp only [integral_finsetSum _ (fun l _ ↦ hf _ _ l),
    integral_finsetSum _ (fun s _ ↦ integrable_finsetSum _ fun l _ ↦ hf _ s l),
    integral_finsetSum _ (fun r _ ↦ integrable_finsetSum _ fun s _ ↦
      integrable_finsetSum _ fun l _ ↦ hf r s l)]

private def wickTraceCoefficient (A₀ A B : Matrix I I ℂ) (k : ℕ) : ℂ :=
  (k : ℂ) * (A₀.trace * (A * B).trace) + (A * A₀ * B).trace + (A * B * A₀).trace

private theorem trace_rowPair_moment (A₀ A B : Matrix I I ℂ) :
    let E (g : Sample (Fin k × I)) := (unnormalizedRowOutput A₀ g).trace *
      (centeredRowOutput A g * centeredRowOutput B g).trace
    Integrable E (law (Fin k × I)) ∧
      (∫ g, E g ∂law (Fin k × I)) = (k : ℂ) ^ 2 * wickTraceCoefficient A₀ A B k := by
  intro E
  have h := trace_rowSums_integral (k := k) A₀ A B (fun r _ ↦ r) (fun _ s ↦ s)
    (fun _ s ↦ s) (fun r _ ↦ r)
  dsimp only at h
  change Integrable E _ ∧ (∫ g, E g ∂law (Fin k × I)) = _ at *
  refine ⟨h.1, h.2.trans ?_⟩
  have hForward (l s : Fin k) : (s = l ∧ l = s) ↔ l = s :=
    ⟨And.right, fun h ↦ ⟨h.symm, h⟩⟩
  simp only [rowTriple_moment]
  simp [hForward, Finset.sum_add_distrib, Finset.sum_ite_eq',
    wickTraceCoefficient, nsmul_eq_mul, pow_two, mul_assoc]
  ring

private theorem trace_rowDiagonal_moment (A₀ A B : Matrix I I ℂ) :
    let E (g : Sample (Fin k × I)) := (unnormalizedRowOutput A₀ g).trace *
      ((centeredRowOutput A g).trace * (centeredRowOutput B g).trace)
    Integrable E (law (Fin k × I)) ∧
      (∫ g, E g ∂law (Fin k × I)) = (k : ℂ) * wickTraceCoefficient A₀ A B k := by
  intro E
  have h := trace_rowSums_integral (k := k) A₀ A B (fun r _ ↦ r) (fun r _ ↦ r)
    (fun _ s ↦ s) (fun _ s ↦ s)
  have heq (g : Sample (Fin k × I)) :
      E g = (unnormalizedRowOutput A₀ g).trace *
        ∑ r : Fin k, ∑ s : Fin k, centeredRowOutput A g r r * centeredRowOutput B g s s := by
    unfold E
    apply congrArg ((unnormalizedRowOutput A₀ g).trace * ·)
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [show E = fun g ↦ (unnormalizedRowOutput A₀ g).trace *
    ∑ r : Fin k, ∑ s : Fin k, centeredRowOutput A g r r * centeredRowOutput B g s s from funext heq]
  refine ⟨h.1, h.2.trans ?_⟩
  have hDiag (r s : Fin k) :
      (∑ l : Fin k, ∫ g, unnormalizedRowOutput A₀ g l l * centeredRowOutput A g r r *
        centeredRowOutput B g s s ∂law (Fin k × I)) =
        if s = r then wickTraceCoefficient A₀ A B k else 0 := by
    by_cases hs : s = r
    · subst s
      have htwo (l : Fin k) : (r = l ∧ l = r) ↔ l = r := ⟨And.right, fun h ↦ ⟨h.symm, h⟩⟩
      simp [rowTriple_moment, htwo, Finset.sum_add_distrib, Finset.sum_ite_eq',
        wickTraceCoefficient, nsmul_eq_mul]
      ring
    · simp [rowTriple_moment, hs, Ne.symm hs]
  simp [hDiag, Finset.sum_ite_eq', nsmul_eq_mul]

variable [NeZero k]

omit [DecidableEq I] in
private theorem traceless_deletionRowOutput (A : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    Matrix.tracelessPart (deletionRowOutput A g) =
      ((k : ℂ)⁻¹) • Matrix.tracelessPart (centeredRowOutput A g) := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  ext r s
  simp only [Matrix.tracelessPart, deletionRowOutput, unnormalizedRowOutput, centeredRowOutput,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.sub_apply,
    Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul]
  field_simp
  ring

private theorem trace_traceless_mul (X Y : Matrix (Fin k) (Fin k) ℂ) :
    (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace =
      (X * Y).trace - (k : ℂ)⁻¹ * (X.trace * Y.trace) := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [Matrix.tracelessPart, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- The cubic Gaussian Wick moment in the checkerboard signed term.
All three row outputs use the original shared Gaussian sample and the
one-over-row-count normalization of the row channel. -/
theorem checkerboard_signedWick_integrable_and_eq (A₀ A B : Matrix I I ℂ) :
    let E (g : Sample (Fin k × I)) := (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput A g) *
        Matrix.tracelessPart (deletionRowOutput B g)).trace
    Integrable E (law (Fin k × I)) ∧
      (∫ g, E g ∂law (Fin k × I)) =
        (1 - ((k : ℂ) ^ 2)⁻¹) *
          (A * (A₀.trace • B + ((k : ℂ)⁻¹) • (A₀ * B + B * A₀))).trace := by
  intro E
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  let f (g : Sample (Fin k × I)) := (unnormalizedRowOutput A₀ g).trace *
    (centeredRowOutput A g * centeredRowOutput B g).trace
  let d (g : Sample (Fin k × I)) := (unnormalizedRowOutput A₀ g).trace *
    ((centeredRowOutput A g).trace * (centeredRowOutput B g).trace)
  have hf : Integrable f (law (Fin k × I)) ∧
      (∫ g, f g ∂law (Fin k × I)) = (k : ℂ) ^ 2 * wickTraceCoefficient A₀ A B k :=
    trace_rowPair_moment A₀ A B
  have hd : Integrable d (law (Fin k × I)) ∧
      (∫ g, d g ∂law (Fin k × I)) = (k : ℂ) * wickTraceCoefficient A₀ A B k :=
    trace_rowDiagonal_moment A₀ A B
  have heq (g : Sample (Fin k × I)) :
      (deletionRowOutput A₀ g).trace * (Matrix.tracelessPart (deletionRowOutput A g) *
        Matrix.tracelessPart (deletionRowOutput B g)).trace =
      ((k : ℂ)⁻¹) ^ 3 * (f g - (k : ℂ)⁻¹ * d g) := by
    rw [traceless_deletionRowOutput, traceless_deletionRowOutput, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, trace_traceless_mul]
    simp only [deletionRowOutput, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, smul_eq_mul, f, d, unnormalizedRowOutput]
    ring
  rw [show E = fun g ↦ ((k : ℂ)⁻¹) ^ 3 * (f g - (k : ℂ)⁻¹ * d g) from funext heq]
  refine ⟨(hf.1.sub (hd.1.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hf.1 (hd.1.const_mul _), integral_const_mul, hf.2, hd.2]
  simp only [wickTraceCoefficient, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc]
  field_simp
  ring

/-- The contracted form of the checkerboard signed Wick identity. -/
theorem checkerboard_signedWick (A₀ A B : Matrix I I ℂ) :
    (∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput A g) *
        Matrix.tracelessPart (deletionRowOutput B g)).trace ∂law (Fin k × I)) =
      (1 - ((k : ℂ) ^ 2)⁻¹) *
        (A * (A₀.trace • B + ((k : ℂ)⁻¹) • (A₀ * B + B * A₀))).trace :=
  (checkerboard_signedWick_integrable_and_eq (k := k) A₀ A B).2

end PEPSProofs.ReadoutBorn
