import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local operator estimate for the tube construction in
`app:separatortubes`. A single term of a matrix entry uses each site once.
The resulting constant is uniform in the surrounding tube and exterior. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section
open Finset

variable {Site I J P B : Type*}

private theorem localProduct_sub_le (f g : Site → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hg : ∀ s, ‖g s‖ ≤ 1) (hd : ∀ s, ‖f s - g s‖ ≤ δ) (u : Finset Site) :
    ‖(∏ s ∈ u, f s) - ∏ s ∈ u, g s‖ ≤ (2 ^ u.card - 1) * δ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    have hfa : ‖f a‖ ≤ 2 := by
      linarith only [norm_sub_norm_le (f a) (g a), hd a, hg a, hδ₁]
    have hgu : ‖∏ s ∈ u, g s‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun s _ ↦ hg s))
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have hsplit (x y : ℂ) : f a * x - g a * y = f a * (x - y) + (f a - g a) * y := by
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul hfa ih (norm_nonneg _) (by norm_num))
      (mul_le_mul (hd a) hgu (norm_nonneg _) hδ)).trans_eq (by rw [pow_succ]; ring)

variable [Fintype Site] [Fintype J]

/-- Contraction of one column or two-column cap. `J` indexes the internal
bond assignments, and `lookup` supplies the five local legs at each site. -/
def localBlockMatrix (lookup : P → B → J → Site → I) (A : Site → I → ℂ) :
    Matrix P B ℂ :=
  Matrix.of fun p b ↦ ∑ j, ∏ s, A s (lookup p b j s)

/-- First sum over internal configurations, keeping both open indices fixed. -/
theorem localBlockMatrix_entry_lipschitz (lookup : P → B → J → Site → I)
    (A A₀ : Site → I → ℂ) {δ : ℝ} (hsize : Fintype.card Site ≤ 10) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (h₀ : ∀ s i, ‖A₀ s i‖ ≤ 1) (hd : ∀ s i, ‖A s i - A₀ s i‖ ≤ δ)
    (p : P) (b : B) :
    ‖localBlockMatrix lookup A p b - localBlockMatrix lookup A₀ p b‖ ≤
      Fintype.card J * (2 ^ 10 * δ) := by
  simp only [localBlockMatrix, Matrix.of_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, 2 ^ 10 * δ := by
      refine sum_le_sum fun j _ ↦ ?_
      have h := localProduct_sub_le (fun s ↦ A s (lookup p b j s))
        (fun s ↦ A₀ s (lookup p b j s)) hδ hδ₁ (fun s ↦ h₀ s _) (fun s ↦ hd s _) univ
      rw [card_univ] at h
      exact h.trans (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
        (pow_le_pow_right₀ (by norm_num) hsize)) hδ)
    _ = _ := by simp

variable [Fintype P] [Fintype B] [DecidableEq B]

private theorem blockMatrix_opNorm_le (M : Matrix P B ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ p b, ‖M p b‖ ≤ C) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ Fintype.card P * (Fintype.card B * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let y := M.toEuclideanLin x
  calc
    ‖y‖ ≤ ∑ p, ‖y p‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ _p : P, ∑ _b : B, C * ‖x‖ := by
      refine sum_le_sum fun p _ ↦ ?_
      change ‖∑ b, M p b * x b‖ ≤ _
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hM p b) (PiLp.norm_apply_le x b) (norm_nonneg _) hC
    _ = _ := by simp [mul_assoc]

/-- The column or cap as a map between Euclidean spaces. -/
def localBlockOperator (lookup : P → B → J → Site → I) (A : Site → I → ℂ) :
    EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ P :=
  (localBlockMatrix lookup A).toEuclideanLin.toContinuousLinearMap

/-- Uniform in the choice of at most ten tensors and all routing data. -/
def localBlockConstant (P B J : Type*) [Fintype P] [Fintype B] [Fintype J] : ℝ :=
  (Fintype.card P : ℝ) * Fintype.card B * Fintype.card J * 2 ^ 10

/-- Local operator estimate for the column sweep. A Frobenius bound may be
used for each tensor by bounding the norm of each coordinate by its ℓ² norm. -/
theorem localBlockOperator_lipschitz (lookup : P → B → J → Site → I)
    (A A₀ : Site → I → ℂ) {δ : ℝ} (hsize : Fintype.card Site ≤ 10) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (h₀ : ∀ s i, ‖A₀ s i‖ ≤ 1) (hd : ∀ s i, ‖A s i - A₀ s i‖ ≤ δ) :
    ‖localBlockOperator lookup A - localBlockOperator lookup A₀‖ ≤ localBlockConstant P B J * δ := by
  have h := blockMatrix_opNorm_le (localBlockMatrix lookup A - localBlockMatrix lookup A₀)
    (C := Fintype.card J * (2 ^ 10 * δ)) (by positivity)
    (localBlockMatrix_entry_lipschitz lookup A A₀ hsize hδ hδ₁ h₀ hd)
  rw [map_sub, map_sub] at h
  simpa only [localBlockOperator, localBlockConstant, mul_assoc] using h

/-- The squared Frobenius tolerances used for the site balls suffice. -/
theorem localBlockOperator_frobenius_lipschitz [Fintype I] (lookup : P → B → J → Site → I)
    (A A₀ : Site → I → ℂ) {δ : ℝ} (hsize : Fintype.card Site ≤ 10) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (h₀ : ∀ s i, ‖A₀ s i‖ ≤ 1)
    (hd : ∀ s, ∑ i, ‖A s i - A₀ s i‖ ^ 2 ≤ δ ^ 2) :
    ‖localBlockOperator lookup A - localBlockOperator lookup A₀‖ ≤ localBlockConstant P B J * δ := by
  refine localBlockOperator_lipschitz lookup A A₀ hsize hδ hδ₁ h₀ fun s i ↦ ?_
  exact le_of_sq_le_sq ((single_le_sum (f := fun j ↦ ‖A s j - A₀ s j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans (hd s)) hδ

section Padding

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Identity on a spectator index `S`, represented as a Hilbert direct sum.
An index records the unused inputs and the outputs already emitted. -/
def padOperator (S : Type*) [Fintype S] (F : X →L[ℂ] Y) :
    (PiLp 2 fun _ : S ↦ X) →L[ℂ] (PiLp 2 fun _ : S ↦ Y) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S ↦ Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun s ↦ F.comp (PiLp.proj 2 (fun _ : S ↦ X) s))

/-- Padding acts separately on every spectator value. -/
theorem padOperator_apply (S : Type*) [Fintype S] (F : X →L[ℂ] Y)
    (x : PiLp 2 fun _ : S ↦ X) (s : S) : padOperator S F x s = F (x s) := by
  rfl

/-- The number of spectator configurations does not enter the operator bound. -/
theorem norm_padOperator_le (S : Type*) [Fintype S] (F : X →L[ℂ] Y) :
    ‖padOperator S F‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun x ↦ ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  rw [padOperator_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) _

/-- The same estimate applies to the error in a padded factor. -/
theorem norm_padOperator_sub_le (S : Type*) [Fintype S] (F G : X →L[ℂ] Y) :
    ‖padOperator S F - padOperator S G‖ ≤ ‖F - G‖ := by
  exact norm_padOperator_le S (F - G)

end Padding

/-- The local Frobenius tolerances give the very same constant after
padding with identities on earlier outputs and later boundary inputs. -/
theorem paddedLocalBlockOperator_lipschitz (S : Type*) [Fintype S] [Fintype I]
    (lookup : P → B → J → Site → I) (A A₀ : Site → I → ℂ) {δ : ℝ}
    (hsize : Fintype.card Site ≤ 10) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (h₀ : ∀ s i, ‖A₀ s i‖ ≤ 1) (hd : ∀ s, ∑ i, ‖A s i - A₀ s i‖ ^ 2 ≤ δ ^ 2) :
    ‖padOperator S (localBlockOperator lookup A) - padOperator S (localBlockOperator lookup A₀)‖ ≤
      localBlockConstant P B J * δ := by
  exact (norm_padOperator_sub_le S _ _).trans
    (localBlockOperator_frobenius_lipschitz lookup A A₀ hsize hδ hδ₁ h₀ hd)

end

end PEPSProofs.SignedLocalProduct
