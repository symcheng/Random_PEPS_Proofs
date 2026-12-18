import PEPSProofs.CheckerboardCurveExpansion
import PEPSProofs.ReadoutWickPermutation
import Mathlib.GroupTheory.Perm.Fin

/-! Insert one quadratic form into a Gaussian Wick moment.
Pairing the extra coordinate with itself gives a trace. Each
other pairing multiplies a single coefficient on the right. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

open scoped ComplexConjugate

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def cbCurveForm (M : Matrix I I ℂ) (g : Sample I) :=
  deletionRawQuadratic (fun a ↦ M a.1 a.2) g

def cbCurveCycle (A : J → Matrix I I ℂ) (π : Equiv.Perm J) :=
  ∑ i : J → I, ∏ l, A l (i l) (i (π⁻¹ l))

omit [DecidableEq I] in
theorem cbCurve_form_expand (A : J → Matrix I I ℂ) (g : Sample I) :
    (∏ l, cbCurveForm (A l) g) =
      ∑ q : J → I × I, (∏ l, A l (q l).1 (q l).2) *
        ∏ l, coordinate (q l).1 g * conj (coordinate (q l).2 g) := by
  simpa only [cbCurveForm, deletionRawQuadratic, Fintype.piFinset_univ, prod_mul_distrib] using
    (Finset.prod_univ_sum (fun _ : J ↦ (Finset.univ : Finset (I × I)))
      (fun l ij ↦ A l ij.1 ij.2 * (coordinate ij.1 g * conj (coordinate ij.2 g))))

theorem cbCurve_form_cycle (A : J → Matrix I I ℂ) (π : Equiv.Perm J) :
    (∑ q : J → I × I, (∏ l, A l (q l).1 (q l).2) *
      if ∀ j, (q (π j)).2 = (q j).1 then (1 : ℂ) else 0) =
      cbCurveCycle A π := by
  let e := Equiv.arrowProdEquivProdArrow J (fun _ ↦ I) (fun _ ↦ I)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have he (i j : J → I) : (∀ l, j (π l) = i l) ↔ j = fun l ↦ i (π⁻¹ l) := by
    constructor
    · intro h
      funext l
      simpa using h (π⁻¹ l)
    · rintro rfl l
      simp
  change (∑ i : J → I, ∑ j : J → I, (∏ l, A l (i l) (j l)) *
    if ∀ l, j (π l) = i l then (1 : ℂ) else 0) = _
  simp [he, cbCurveCycle, mul_ite]

theorem cbCurve_form_wick (A : J → Matrix I I ℂ) :
    Integrable (fun g ↦ ∏ l, cbCurveForm (A l) g) (law I) ∧
    (∫ g, ∏ l, cbCurveForm (A l) g ∂law I) = ∑ π, cbCurveCycle A π := by
  have hi (q : J → I × I) := wickCoordinate_permutation_integrable
    (fun l ↦ (q l).1) (fun l ↦ (q l).2)
  simp_rw [cbCurve_form_expand]
  refine ⟨integrable_finsetSum _ fun q _ ↦ (hi q).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun q _ ↦ (hi q).const_mul _]
  simp only [integral_const_mul, wickCoordinate_permutation_moment, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun π _ ↦ cbCurve_form_cycle A π

variable {n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem cbCurve_unpair (x : I) (i : Fin n → I) (p : Fin (n + 1))
    (π : Equiv.Perm (Fin n)) (l : Fin (n + 1)) :
    Fin.cons (α := fun _ ↦ I) x i ((Equiv.Perm.decomposeFin.symm (p,π))⁻¹ l) =
      Fin.cons (α := fun _ ↦ I) x (fun j ↦ i (π⁻¹ j)) (Equiv.swap 0 p l) := by
  obtain ⟨m, rfl⟩ := (Equiv.Perm.decomposeFin.symm (p,π)).surjective l
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  cases m using Fin.cases with
  | zero => simp
  | succ j => simp

omit [DecidableEq I] in
theorem cbCurve_open_cycle (M : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ) (p : Fin (n + 1))
    (π : Equiv.Perm (Fin n)) :
    cbCurveCycle (Fin.cons M A) (Equiv.Perm.decomposeFin.symm (p,π)) =
      ∑ i : Fin n → I, ∑ x : I,
        let j := Fin.cons (α := fun _ ↦ I) x (fun l ↦ i (π⁻¹ l))
        M x (j p) * ∏ l, A l (i l) (j (Equiv.swap 0 p l.succ)) := by
  unfold cbCurveCycle
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ I)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
  simp only [Fin.consEquiv_apply, cbCurve_unpair, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Equiv.swap_apply_left]

omit [DecidableEq I] in
theorem cbCurve_trace_cycle (M : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ)
    (π : Equiv.Perm (Fin n)) :
    cbCurveCycle (Fin.cons M A) (Equiv.Perm.decomposeFin.symm (0,π)) =
      M.trace * cbCurveCycle A π := by
  rw [cbCurve_open_cycle, cbCurveCycle, Finset.mul_sum]
  simp only [Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

omit [DecidableEq I] in
theorem cbCurve_product_cycle (M : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ)
    (p : Fin n) (π : Equiv.Perm (Fin n)) :
    cbCurveCycle (Fin.cons M A) (Equiv.Perm.decomposeFin.symm (p.succ,π)) =
      cbCurveCycle (Function.update A p (A p * M)) π := by
  rw [cbCurve_open_cycle, cbCurveCycle]
  refine sum_congr rfl fun i _ ↦ ?_
  let C := ∏ l ∈ univ.erase p, A l (i l) (i (π⁻¹ l))
  have hr : (∏ l ∈ univ.erase p, Function.update A p (A p * M) l (i l) (i (π⁻¹ l))) = C := by
    exact prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [← mul_prod_erase _ _ (mem_univ p), hr, Function.update_self, Matrix.mul_apply, Finset.sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← mul_prod_erase _ _ (mem_univ p), Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ,
    mul_left_comm, mul_assoc]
  refine congrArg (_ * ·) ?_
  apply congrArg
  refine prod_congr rfl fun l hl ↦ ?_
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    (fun h ↦ (mem_erase.mp hl).1 (Fin.succ_injective _ h)), Fin.cons_succ]

theorem cbCurve_wick_insert (M : Matrix I I ℂ) (A : Fin n → Matrix I I ℂ) :
    (∫ g, cbCurveForm M g * ∏ l, cbCurveForm (A l) g ∂law I) =
      M.trace * (∫ g, ∏ l, cbCurveForm (A l) g ∂law I) +
      ∑ p, ∫ g, ∏ l, cbCurveForm (Function.update A p (A p * M) l) g ∂law I := by
  have h := (cbCurve_form_wick (Fin.cons (α := fun _ ↦ Matrix I I ℂ) M A)).2
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
  rw [h, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [cbCurve_trace_cycle, cbCurve_product_cycle, ← Finset.mul_sum, (cbCurve_form_wick _).2]

theorem cbCurve_wick_four (M A B C : Matrix I I ℂ) :
    (∫ g, cbCurveForm M g * (cbCurveForm A g * cbCurveForm B g * cbCurveForm C g) ∂law I) =
      M.trace * (∫ g, cbCurveForm A g * cbCurveForm B g * cbCurveForm C g ∂law I) +
      ((∫ g, cbCurveForm (A * M) g * cbCurveForm B g * cbCurveForm C g ∂law I) +
       (∫ g, cbCurveForm A g * cbCurveForm (B * M) g * cbCurveForm C g ∂law I) +
       (∫ g, cbCurveForm A g * cbCurveForm B g * cbCurveForm (C * M) g ∂law I)) := by
  simpa [Fin.sum_univ_three, Fin.prod_univ_three, Function.update, mul_assoc, add_assoc] using
    cbCurve_wick_insert M ![A, B, C]

theorem cbCurve_wick_three (M A B : Matrix I I ℂ) :
    (∫ g, cbCurveForm M g * (cbCurveForm A g * cbCurveForm B g) ∂law I) =
      M.trace * (∫ g, cbCurveForm A g * cbCurveForm B g ∂law I) +
      ((∫ g, cbCurveForm (A * M) g * cbCurveForm B g ∂law I) +
       (∫ g, cbCurveForm A g * cbCurveForm (B * M) g ∂law I)) := by
  simpa [Fin.sum_univ_two, Fin.prod_univ_two, Function.update] using
    cbCurve_wick_insert M ![A, B]

end PEPSProofs.ReadoutBorn
