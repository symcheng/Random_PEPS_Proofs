import PEPSProofs.CheckerboardWardTwirl
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Cycle counts for the Gram matrix and right-hand side of the local
Haar equations in fd:eq:checker6purity. A singleton orbit contributes
one free label, just like a longer cycle. -/

open Matrix PermutationRepresentation TensorPower
open scoped Matrix Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {k : ℕ} {Ω : Type*}

def cbWardCycles (σ : Equiv.Perm (Fin k)) := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

theorem cbWard_fixed_eq (σ : Equiv.Perm (Fin k)) (x : Fin k → Ω)
    (hx : copyPerm Ω k σ x = x) {i j : Fin k} (h : σ.SameCycle i j) : x i = x j := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simpa [Equiv.Perm.inv_def] using
      congrFun hx (σ ((σ ^ n) i))

def cbWardFixedWords (Ω : Type*) (σ : Equiv.Perm (Fin k)) :
    {x : Fin k → Ω // copyPerm Ω k σ x = x} ≃ (Quotient (Equiv.Perm.SameCycle.setoid σ) → Ω) where
  toFun x := Quotient.lift x.val (fun _ _ h ↦ cbWard_fixed_eq σ x.val x.property h)
  invFun f := ⟨fun i ↦ f (Quotient.mk _ i), by
    funext i
    apply congrArg f
    apply Quotient.sound
    exact (Equiv.Perm.sameCycle_symm_apply_left).mpr (Equiv.Perm.SameCycle.refl σ i)⟩
  left_inv _ := rfl
  right_inv f := by
    funext i
    induction i using Quotient.inductionOn
    rfl

variable [Fintype Ω] [DecidableEq Ω]

theorem cbWard_cycle_trace (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm (Fin k)) :
    (permOp (copyPerm Ω k) σ).trace = (Fintype.card Ω : ℂ) ^ cbWardCycles σ := by
  classical
  have hc : Fintype.card {x : Fin k → Ω // copyPerm Ω k σ x = x} =
      Fintype.card Ω ^ cbWardCycles σ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (cbWardFixedWords Ω σ),
      Nat.card_fun, Nat.card_eq_fintype_card (α := Ω)]
    rfl
  rw [← Nat.cast_pow, ← hc, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  simp [Matrix.trace, permOp_apply_apply]

theorem cbWard_cycles_inv (σ : Equiv.Perm (Fin k)) : cbWardCycles σ⁻¹ = cbWardCycles σ := by
  have he : Equiv.Perm.SameCycle.setoid σ⁻¹ = Equiv.Perm.SameCycle.setoid σ :=
    Setoid.ext fun _ _ ↦ Equiv.Perm.sameCycle_inv
  unfold cbWardCycles
  rw [he]

def cbWardSeparate (Ω Δ : Type*) (k : ℕ) :
    (Fin k → Ω × Δ) ≃ (Fin k → Ω) × (Fin k → Δ) :=
  Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ Ω) (fun _ ↦ Δ)

variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ]

theorem cbWard_permutation_prod (Ω Δ : Type*) [Fintype Ω] [Fintype Δ] [DecidableEq Ω] [DecidableEq Δ]
    (σ : Equiv.Perm (Fin k)) :
    let e := cbWardSeparate Ω Δ k
    permOp (copyPerm (Ω × Δ) k) σ =
      (permOp (copyPerm Ω k) σ ⊗ₖ permOp (copyPerm Δ k) σ).submatrix e e := by
  intro e
  ext x y
  have he : copyPerm (Ω × Δ) k σ y = x ↔
      copyPerm Ω k σ (e y).1 = (e x).1 ∧ copyPerm Δ k σ (e y).2 = (e x).2 := by
    rw [← e.injective.eq_iff, Prod.mk.injEq]
    rfl
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, permOp_apply_apply, he]
  simp only [ite_and, ite_mul, one_mul, zero_mul]

def cbWardLegOperator (Ω Δ : Type*) [Fintype Ω] [Fintype Δ] [DecidableEq Ω] [DecidableEq Δ]
    (τ : Equiv.Perm (Fin k)) :=
  let e := cbWardSeparate Ω Δ k
  (permOp (copyPerm Ω k) τ ⊗ₖ (1 : Matrix (Fin k → Δ) (Fin k → Δ) ℂ)).submatrix e e

theorem cbWard_leg_rhs (Ω Δ : Type*) [Fintype Ω] [Fintype Δ] [DecidableEq Ω] [DecidableEq Δ]
    (π τ : Equiv.Perm (Fin k)) :
    (permOp (copyPerm (Ω × Δ) k) π⁻¹ * cbWardLegOperator Ω Δ τ).trace =
      (Fintype.card Ω : ℂ) ^ cbWardCycles (π⁻¹ * τ) * (Fintype.card Δ : ℂ) ^ cbWardCycles π := by
  let e := cbWardSeparate Ω Δ k
  rw [cbWard_permutation_prod, cbWardLegOperator,
    Matrix.submatrix_mul_equiv _ _ e e e, Matrix.trace_submatrix_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← map_mul, Matrix.trace_kronecker,
    cbWard_cycle_trace, cbWard_cycle_trace, cbWard_cycles_inv]

abbrev CbWardWhite := Fin 6 × Fin 2

def cbWardWhiteProbe (τ ρ : Equiv.Perm (Fin k)) (s : ℂ) :=
  cbWardLegOperator (Fin 6) (Fin 2) τ - s • cbWardLegOperator (Fin 6) (Fin 2) ρ

def cbWardWhiteGram (τ ρ : Equiv.Perm (Fin k)) (s : ℂ) (c : Equiv.Perm (Fin k) → ℂ) : Prop :=
  ∀ π, (∑ σ, c σ * 12 ^ cbWardCycles (π⁻¹ * σ)) =
    (6 ^ cbWardCycles (π⁻¹ * τ) - s * 6 ^ cbWardCycles (π⁻¹ * ρ)) * 2 ^ cbWardCycles π

theorem cbWard_white_system (τ ρ : Equiv.Perm (Fin k)) (s : ℂ) (c : Equiv.Perm (Fin k) → ℂ) :
    cbWardWhiteGram τ ρ s c ↔ cbWardTwirlSystem (cbWardWhiteProbe τ ρ s) c := by
  unfold cbWardTwirlSystem cbWardWhiteGram cbWardWhiteProbe
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    cbWard_leg_rhs, cbWard_cycle_trace, Fintype.card_prod, Fintype.card_fin, sub_mul, mul_assoc]
  norm_num

theorem cbWard_white_twirl (hk : k ≤ 12) (τ ρ : Equiv.Perm (Fin k)) (s : ℂ)
    (c : Equiv.Perm (Fin k) → ℂ) :
    cbWardWhiteGram τ ρ s c ↔ unitaryTwirl (cbWardWhiteProbe τ ρ s) =
      ∑ σ, c σ • permOp (copyPerm CbWardWhite k) σ := by
  rw [cbWard_white_system, cbWard_twirl_iff (by norm_num [Fintype.card_prod]; exact hk)]

theorem cbWard_white_unique (hk : k ≤ 12) (τ ρ : Equiv.Perm (Fin k)) (s : ℂ) :
    ∃! c, cbWardWhiteGram τ ρ s c := by
  simp_rw [cbWard_white_system]
  exact cbWard_twirl_unique (by norm_num [Fintype.card_prod]; exact hk) _

end PEPSProofs.ReadoutBorn
