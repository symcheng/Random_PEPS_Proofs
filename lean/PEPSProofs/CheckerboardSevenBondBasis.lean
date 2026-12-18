import PEPSProofs.FrontierTracelessBasis

/-! The Hermitian bond basis used for marked labels (main.tex 9225–9229).
We use the existing Hilbert–Schmidt basis, with the identity numbered zero.
The coordinate kernel includes the factor 1/D for the normalized trace. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open PEPSProofs.FrontierTracelessBasis
open Matrix

variable {D : ℕ} [NeZero D]

def bondIndex (D : ℕ) [NeZero D] : Fin (D ^ 2) ≃ Option (Direction D) :=
  let e : Fin (D ^ 2) ≃ Option (Direction D) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_option, card_direction,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (NeZero.ne D)))])
  e.trans (Equiv.swap (e 0) none)

theorem bondIndex_zero : bondIndex D 0 = none := by
  simp only [bondIndex, Equiv.trans_apply, Equiv.swap_apply_left]

def bondObservable (j : Fin (D ^ 2)) : Matrix (Fin D) (Fin D) ℂ :=
  Real.sqrt (D : ℝ) • fullObservable (bondIndex D j)

theorem bondObservable_zero : bondObservable (D := D) 0 = 1 := by
  have hd : Real.sqrt (D : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))).ne'
  rw [bondObservable, bondIndex_zero, fullObservable, identityDirection, smul_smul,
    mul_inv_cancel₀ hd, one_smul]

theorem bondObservable_hermitian (j : Fin (D ^ 2)) : (bondObservable j).IsHermitian := by
  exact (fullObservable_hermitian _).smul (IsSelfAdjoint.all (Real.sqrt (D : ℝ)))

theorem bondObservable_trace (i j : Fin (D ^ 2)) :
    (bondObservable i * bondObservable j).trace = if i = j then (D : ℂ) else 0 := by
  have h := fullObservable_pair_trace (bondIndex D i) (bondIndex D j)
  rw [bondObservable, bondObservable, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (Nat.cast_nonneg D), Matrix.trace_smul, h, Complex.real_smul,
    Complex.ofReal_natCast]
  simp only [(bondIndex D).apply_eq_iff_eq, mul_ite, mul_one, mul_zero]

abbrev Pair (D : ℕ) := Fin D × Fin D

def bondKernel (j : Fin (D ^ 2)) (x : Pair D) : ℂ :=
  (D : ℂ)⁻¹ * bondObservable j x.1 x.2

theorem kernel_trace (j : Fin (D ^ 2)) :
    ∑ a, bondKernel j (a, a) = if j = 0 then 1 else 0 := by
  have h := bondObservable_trace j 0
  rw [bondObservable_zero, Matrix.mul_one, Matrix.trace] at h
  simp only [bondKernel, ← Finset.mul_sum]
  change (D : ℂ)⁻¹ * ∑ a, (bondObservable j).diag a = _
  rw [h, mul_ite, mul_zero, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne D))]

/-- Resolution of the identity with the transpose on the second endpoint.
The Hilbert–Schmidt calculation generalizes cbWard_full_directions. -/
theorem bond_resolution (x y : Pair D) :
    ∑ j, fullObservable (bondIndex D j) x.1 x.2 * fullObservable (bondIndex D j) y.2 y.1 =
      (1 : Matrix (Pair D) (Pair D) ℂ) y x := by
  rw [(bondIndex D).sum_comp (fun j ↦ fullObservable j x.1 x.2 * fullObservable j y.2 y.1)]
  have h := (fullBasis D).sum_inner_mul_inner (flatten (Matrix.single x.1 x.2 (1 : ℂ)))
    (flatten (Matrix.single y.1 y.2 (1 : ℂ)))
  simp only [fullBasis_apply, flatten_inner, Matrix.conjTranspose_single, star_one,
    (fullObservable_hermitian _).eq, Matrix.trace_single_mul, one_smul] at h
  simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h
  simp only [Matrix.one_apply, Prod.ext_iff]
  exact h

theorem kernel_pair (x y : Pair D) :
    ∑ j, bondKernel j x * bondKernel j y.swap =
      (D : ℂ)⁻¹ * (1 : Matrix (Pair D) (Pair D) ℂ) y x := by
  rw [← bond_resolution, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bondKernel, bondObservable, Matrix.smul_apply, Complex.real_smul,
    Prod.fst_swap, Prod.snd_swap]
  have hs : (Real.sqrt (D : ℝ) : ℂ) ^ 2 = D := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
  have hd : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  field_simp
  rw [hs]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
