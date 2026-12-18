import PEPSProofs.CheckerboardCurveWick

/-! Extend the Wick insertion formula to polynomial expressions in quadratic
forms. The second function records the sum of all single replacements
A ↦ A M in the product. This lets us differentiate matrix powers and
products of traces without enumerating permutations. -/

open MeasureTheory QICLean.ComplexGaussian Finset

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {M : Matrix I I ℂ}
  {f df g dg : Sample I → ℂ}

/-- Formal variation along right multiplication of the coefficients by M. -/
inductive WickDiff (M : Matrix I I ℂ) : (Sample I → ℂ) → (Sample I → ℂ) → Prop
  | const (c : ℂ) : WickDiff M (fun _ ↦ c) 0
  | add {u du v dv} : WickDiff M u du → WickDiff M v dv → WickDiff M (u + v) (du + dv)
  | prepend (A : Matrix I I ℂ) {u du} : WickDiff M u du →
      WickDiff M (cbCurveForm A * u) (cbCurveForm (A * M) * u + cbCurveForm A * du)

theorem WickDiff.form (M A : Matrix I I ℂ) :
    WickDiff M (cbCurveForm A) (cbCurveForm (A * M)) := by
  simpa only [mul_zero, add_zero, mul_one] using WickDiff.prepend A (show WickDiff M 1 0 from WickDiff.const 1)

theorem WickDiff.const_mul (h : WickDiff M f df) (c : ℂ) :
    WickDiff M ((fun _ ↦ c) * f) ((fun _ ↦ c) * df) := by
  induction h with
  | const a => rw [mul_zero]; exact WickDiff.const (c * a)
  | add _ _ ih jh => rw [mul_add, mul_add]; exact ih.add jh
  | prepend A _ ih =>
    rw [mul_add, mul_left_comm (fun _ ↦ c) (cbCurveForm A),
      mul_left_comm (fun _ ↦ c) (cbCurveForm (A * M)), mul_left_comm (fun _ ↦ c) (cbCurveForm A)]
    exact WickDiff.prepend A ih

theorem WickDiff.mul (h : WickDiff M f df) (k : WickDiff M g dg) :
    WickDiff M (f * g) (df * g + f * dg) := by
  induction h with
  | const c => rw [zero_mul, zero_add]; exact k.const_mul c
  | add _ _ ih jh =>
    rw [add_mul, add_mul, add_mul, add_add_add_comm]
    exact ih.add jh
  | prepend A _ ih =>
    rw [add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc, add_assoc, ← mul_add]
    exact WickDiff.prepend A ih

theorem WickDiff.sum {J : Type*} (s : Finset J) {u v : J → Sample I → ℂ}
    (h : ∀ i ∈ s, WickDiff M (u i) (v i)) :
    WickDiff M (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, v i x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [sum_empty]
    exact WickDiff.const 0
  | cons i s hi ih =>
    simp only [sum_cons]
    exact (h i (mem_cons_self ..)).add (ih fun j hj ↦ h j (mem_cons_of_mem hj))

variable {n : ℕ}

private def wickProd (A : Fin n → Matrix I I ℂ) (x : Sample I) : ℂ :=
  ∏ i, cbCurveForm (A i) x

private def wickVar (M : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ) (x : Sample I) : ℂ :=
  ∑ p, wickProd (Function.update A p (A p * M)) x

private theorem wickProd_cons (B : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ) :
    wickProd (Fin.cons B A) = cbCurveForm B * wickProd A := by
  funext x
  simp only [wickProd, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.mul_apply]

private theorem wickVar_cons (M B : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ) :
    wickVar M (Fin.cons B A) = cbCurveForm (B * M) * wickProd A + cbCurveForm B * wickVar M A := by
  funext x
  simp [wickVar, Fin.sum_univ_succ, wickProd, Fin.prod_univ_succ, Function.update, mul_sum, Ne.symm (Fin.succ_ne_zero _)]

private structure WickRule (M : Matrix I I ℂ) (u du : Sample I → ℂ) : Prop where
  base : Integrable u (law I)
  variation : Integrable du (law I)
  inserted : Integrable (fun x ↦ cbCurveForm M x * u x) (law I)
  identity : (∫ x, cbCurveForm M x * u x ∂law I) =
    M.trace * (∫ x, u x ∂law I) + ∫ x, du x ∂law I

private theorem WickRule.add (h : WickRule M f df) (k : WickRule M g dg) :
    WickRule M (f + g) (df + dg) := by
  refine ⟨h.base.add k.base, h.variation.add k.variation, ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add]
    exact h.inserted.add k.inserted
  · simp only [Pi.add_apply, mul_add]
    rw [integral_add h.inserted k.inserted, integral_add h.base k.base,
      integral_add h.variation k.variation, h.identity, k.identity]
    ring

private theorem WickRule.const_mul (h : WickRule M f df) (c : ℂ) :
    WickRule M ((fun _ ↦ c) * f) ((fun _ ↦ c) * df) := by
  refine ⟨h.base.const_mul c, h.variation.const_mul c, ?_, ?_⟩
  · simp only [Pi.mul_apply, mul_left_comm (cbCurveForm M _) c]
    exact h.inserted.const_mul c
  · simp only [Pi.mul_apply, mul_left_comm (cbCurveForm M _) c, integral_const_mul, h.identity]
    ring

variable [DecidableEq I]

private theorem wickRule_prod (M : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ) :
    WickRule M (wickProd A) (wickVar M A) := by
  have hi (p : Fin n) (_ : p ∈ univ) :=
    (cbCurve_form_wick (Function.update A p (A p * M))).1
  refine ⟨(cbCurve_form_wick A).1, integrable_finsetSum _ hi, ?_, ?_⟩
  · have h : Integrable (wickProd (Fin.cons M A)) (law I) :=
      (cbCurve_form_wick _).1
    rw [wickProd_cons] at h
    exact h
  · unfold wickVar wickProd
    rw [integral_finsetSum _ hi]
    exact cbCurve_wick_insert M A

/-- Keep an arbitrary product of test forms in the induction. Prepending
one more coefficient then only changes the test vector. -/
private theorem WickDiff.with_tests (h : WickDiff M f df) (A : Fin n → Matrix I I ℂ) :
    WickRule M (f * wickProd A) (df * wickProd A + f * wickVar M A) := by
  induction h generalizing n with
  | const c =>
    rw [zero_mul, zero_add]
    exact (wickRule_prod M A).const_mul c
  | add _ _ ih jh =>
    rw [add_mul, add_mul, add_mul, add_add_add_comm]
    exact (ih A).add (jh A)
  | prepend B _ ih =>
    have ht := ih (Fin.cons B A)
    rw [wickProd_cons, wickVar_cons] at ht
    convert ht using 1 <;> ring

private theorem WickDiff.rule (h : WickDiff M f df) : WickRule M f df := by
  have ht := h.with_tests (Fin.elim0 : Fin 0 → Matrix I I ℂ)
  have hp : wickProd (Fin.elim0 : Fin 0 → Matrix I I ℂ) = 1 := by
    funext x
    simp [wickProd]
  have hv : wickVar M (Fin.elim0 : Fin 0 → Matrix I I ℂ) = 0 := by
    funext x
    simp [wickVar]
  rwa [hp, hv, mul_one, mul_one, mul_zero, add_zero] at ht

/-- Wick insertion for every polynomial built from Gaussian quadratic forms. -/
theorem WickDiff.integral (h : WickDiff M f df) :
    (∫ x, cbCurveForm M x * f x ∂law I) =
      M.trace * (∫ x, f x ∂law I) + ∫ x, df x ∂law I := by
  exact h.rule.identity

theorem WickDiff.integrable (h : WickDiff M f df) :
    Integrable f (law I) ∧ Integrable df (law I) ∧
      Integrable (fun x ↦ cbCurveForm M x * f x) (law I) := by
  exact ⟨h.rule.base, h.rule.variation, h.rule.inserted⟩

end PEPSProofs.ReadoutBorn
