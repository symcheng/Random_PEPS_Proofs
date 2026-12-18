import PEPSProofs.CheckerboardWardPhysical
import PEPSProofs.FrontierTracelessBasis
import QICLean.ManyBody.Sites.Placement

/-! Expand the two-copy probe in the Hermitian basis already used by
the graph readout. Its identity coordinate gives precisely the
subtracted term of the selected six-dimensional leg. -/

open Matrix TensorPower Finset
open scoped Matrix Kronecker Matrix.Norms.Frobenius ComplexOrder ComplexConjugate
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierTracelessBasis

theorem cbWard_full_directions (a b c d : Fin 6) :
    (∑ j : Option (Direction 6), fullObservable j a b * fullObservable j c d) =
      if d = a ∧ c = b then 1 else 0 := by
  have h := (fullBasis 6).sum_inner_mul_inner (flatten (Matrix.single a b (1 : ℂ)))
    (flatten (Matrix.single d c (1 : ℂ)))
  simp only [fullBasis_apply, flatten_inner, Matrix.conjTranspose_single, star_one,
    (fullObservable_hermitian _).eq, Matrix.trace_single_mul, one_smul] at h
  simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h
  exact h

theorem cbWard_directions (a b c d : Fin 6) :
    (∑ j : Direction 6, observable j a b * observable j c d) =
      (if d = a ∧ c = b then 1 else 0) -
        1 / 6 * (if b = a ∧ d = c then 1 else 0) := by
  have h := cbWard_full_directions a b c d
  rw [Fintype.sum_option] at h
  rw [← h, add_comm, add_sub_assoc]
  suffices hs : fullObservable none a b * fullObservable none c d =
      1 / 6 * (if b = a ∧ d = c then 1 else 0) by rw [hs, sub_self, add_zero]; rfl
  simp only [fullObservable, identityDirection, Matrix.smul_apply, Complex.real_smul,
    Matrix.one_apply, Complex.ofReal_inv]
  have hs : (↑(Real.sqrt (6 : ℝ)) : ℂ) * ↑(Real.sqrt (6 : ℝ)) = 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  by_cases ha : b = a <;> by_cases hc : d = c
  · simp [ha, hc, ← mul_inv, hs]
  all_goals simp [ha, hc, Ne.symm]

open HigherWard

variable {p : ℕ}

def cbWardDirection (p : ℕ) (j : Direction 6) : Matrix (White p) (White p) ℂ :=
  observable j ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)

theorem cbWard_direction_probe (x y : Fin 2 → (White p)) :
    (pairProbe p) x y =
      ∑ j : Direction 6, cbWardDirection p j (x 0) (y 0) * cbWardDirection p j (x 1) (y 1) := by
  have e (τ : Equiv.Perm (Fin 2)) :
      cbWardLegPerm τ y = x ↔
        ((y (τ.symm 0)).1 = (x 0).1 ∧ (y (τ.symm 1)).1 = (x 1).1) ∧
        ((x 0).2 = (y 0).2 ∧ (x 1).2 = (y 1).2) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [cbWardLegPerm, Prod.ext_iff]
    tauto
  simp only [pairProbe, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, cbWard_leg_apply, e, cbWardDirection, Matrix.kroneckerMap_apply]
  simp_rw [mul_mul_mul_comm (observable _ _ _) _ (observable _ _ _), ← Finset.sum_mul,
    cbWard_directions]
  rw [show cbWardPair.symm 0 = 1 by decide, show cbWardPair.symm 1 = 0 by decide,
    show (1 : Equiv.Perm (Fin 2)).symm 0 = 0 from rfl,
    show (1 : Equiv.Perm (Fin 2)).symm 1 = 1 from rfl]
  by_cases h : (x 0).2 = (y 0).2 <;> by_cases h' : (x 1).2 = (y 1).2 <;>
    simp [h, h', Matrix.one_apply, eq_comm]

variable {L : Type*} [Fintype L] [DecidableEq L] (J : Finset L)

def cbWardLabel (p : ℕ) (j : J → Direction 6) (l : L) : Matrix (White p) (White p) ℂ :=
  if h : l ∈ J then cbWardDirection p (j ⟨l, h⟩) else 1

def cbWardRead (p : ℕ) (j : J → Direction 6) := rectKronecker (cbWardLabel J p j)

theorem cbWard_read_split (j : J → Direction 6) (x y : L → (White p)) :
    cbWardRead J p j x y = (∏ l : (Jᶜ : Finset L), (1 : Matrix (White p) (White p) ℂ)
        (x l) (y l)) * ∏ l : J, cbWardDirection p (j l) (x l) (y l) := by
  rw [cbWardRead, rectKronecker_apply, ← Finset.prod_mul_prod_compl J, mul_comm,
    ← Finset.prod_attach, ← Finset.prod_attach J]
  congr 1
  · refine prod_congr (by simp) fun l _ ↦ ?_
    rw [cbWardLabel, dite_eq_right (mem_compl.mp l.property)]
  · refine prod_congr (by simp) fun l _ ↦ ?_
    rw [cbWardLabel, dite_eq_left l.property]

theorem cbWard_signal_observable :
    cbWardObservable J (pairProbe p) 1 =
      ∑ j : J → Direction 6, rectKronecker (cbWardDouble (cbWardRead J p j)) := by
  have h (a b : Fin 2 → (White p)) :
      (1 : Matrix (Fin 2 → (White p)) (Fin 2 → (White p)) ℂ) a b =
      (1 : Matrix (White p) (White p) ℂ) (a 0) (b 0) *
      (1 : Matrix (White p) (White p) ℂ) (a 1) (b 1) := by
    rw [← rectKronecker_one, rectKronecker_apply, Fin.prod_univ_two]
  ext x y
  simp only [cbWardObservable, h, cbWard_direction_probe, Fintype.prod_sum,
    Matrix.sum_apply, rectKronecker_apply, Fin.prod_univ_two, cbWardDouble,
    cbWard_read_split, Finset.prod_mul_distrib, Finset.mul_sum]

omit [Fintype L] in
theorem cbWard_label_hermitian (p : ℕ) (j : J → Direction 6) (l : L) :
    (cbWardLabel J p j l).IsHermitian := by
  unfold cbWardLabel
  split
  · unfold Matrix.IsHermitian cbWardDirection
    rw [Matrix.conjTranspose_kronecker, (observable_hermitian _).eq, Matrix.conjTranspose_one]
  · exact Matrix.isHermitian_one

theorem cbWard_read_hermitian (p : ℕ) (j : J → Direction 6) :
    (cbWardRead J p j).IsHermitian := by
  unfold Matrix.IsHermitian cbWardRead
  rw [Matrix.rectKronecker_conjTranspose]
  exact congrArg _ (funext fun l ↦ (cbWard_label_hermitian J p j l).eq)

theorem cbWard_read_sq {M : Op L p} (hm : M.IsHermitian) (j : J → Direction 6) :
    (M * cbWardRead J p j).trace ^ 2 = ((‖(M * cbWardRead J p j).trace‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', sq, ← Complex.star_def,
    ← Matrix.trace_conjTranspose, conjTranspose_mul, hm.eq, (cbWard_read_hermitian J p j).eq,
    Matrix.trace_mul_comm (cbWardRead J p j)]

theorem cbWard_double_trace (M N : Op L p) :
    (rectKronecker (cbWardDouble M) * rectKronecker (cbWardDouble N)).trace =
      (M * N).trace ^ 2 := by
  rw [Matrix.rectKronecker_mul]
  have h := ManyBody.trace_prodOp (X := fun _ : Fin 2 ↦ L → (White p)) (fun _ ↦ M * N)
  rw [Fin.prod_univ_two, ← sq] at h
  exact h

def cbWardEnergy (M : Op L p) : ℝ :=
  ∑ j : J → Direction 6, ‖(M * cbWardRead J p j).trace‖ ^ 2

theorem cbWard_rawX_eq {M : Op L p} (hm : M.IsHermitian) :
    cbWardRawX J M = (cbWardEnergy J M : ℂ) := by
  change (rectKronecker (cbWardDouble M) * cbWardObservable J (pairProbe p) 1).trace = _
  rw [cbWard_signal_observable, Matrix.mul_sum, Matrix.trace_sum, cbWardEnergy, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cbWard_double_trace, cbWard_read_sq J hm]

end PEPSProofs.ReadoutBorn
