import PEPSProofs.ReadoutWishartAlignment
import Mathlib.Analysis.Matrix.Order

/-! The inverse trace gives a lower spectral floor for the two-row Gaussian
Gram used at each endpoint of the three-site seed. -/

open QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {n : ℕ}

def seedWishartRows (x y : Sample (Fin n)) : Matrix (Fin 2) (Fin n) ℂ :=
  Matrix.of fun i j ↦ sampleEquiv (if i = 0 then x else y) j

def seedWishartGram (x y : Sample (Fin n)) : Matrix (Fin 2) (Fin 2) ℂ :=
  seedWishartRows x y * (seedWishartRows x y)ᴴ

theorem seedWishartGram_posSemidef (x y : Sample (Fin n)) : (seedWishartGram x y).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem seedWishartGram_entry (x y : Sample (Fin n)) (i j : Fin 2) : seedWishartGram x y i j =
    ⟪sampleEquiv (if j = 0 then x else y), sampleEquiv (if i = 0 then x else y)⟫_ℂ := by
  simp only [seedWishartGram, seedWishartRows, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]

theorem seedWishartGram_trace (x y : Sample (Fin n)) : (seedWishartGram x y).trace = (seedWishartTrace x y : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_two, seedWishartGram_entry, inner_self_eq_norm_sq_to_K, seedWishartTrace]

theorem seedWishartGram_det (x y : Sample (Fin n)) : (seedWishartGram x y).det = (seedWishartDet x y : ℂ) := by
  have h₁ : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.det_fin_two, seedWishartGram_entry, ite_true, h₁, ite_false,
    inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]
  change (‖x‖ : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 -
    ⟪sampleEquiv y, sampleEquiv x⟫_ℂ * ⟪sampleEquiv x, sampleEquiv y⟫_ℂ = _
  rw [← inner_conj_symm (sampleEquiv y) (sampleEquiv x), mul_comm (conj ⟪sampleEquiv x, sampleEquiv y⟫_ℂ),
    Complex.mul_conj']
  norm_cast

private theorem seedWishartGram_eigenvalues_trace_det (x y : Sample (Fin n)) :
    let l := (seedWishartGram_posSemidef x y).isHermitian.eigenvalues
    seedWishartTrace x y = l 0 + l 1 ∧ seedWishartDet x y = l 0 * l 1 := by
  intro l
  have hτ := (seedWishartGram_posSemidef x y).isHermitian.trace_eq_sum_eigenvalues
  have hd := (seedWishartGram_posSemidef x y).isHermitian.det_eq_prod_eigenvalues
  constructor
  · simpa [seedWishartGram_trace, Fin.sum_univ_two, l] using
      congrArg (RCLike.re : ℂ → ℝ) hτ
  · simpa [seedWishartGram_det, Fin.prod_univ_two, ← RCLike.ofReal_mul, l] using
      congrArg (RCLike.re : ℂ → ℝ) hd

theorem seedWishartGram_eigenvalues_ge_invTrace (x y : Sample (Fin n)) (hd : 0 < seedWishartDet x y)
    (i : Fin 2) : (seedWishartInvTrace x y)⁻¹ ≤ (seedWishartGram_posSemidef x y).isHermitian.eigenvalues i := by
  let l := (seedWishartGram_posSemidef x y).isHermitian.eigenvalues
  have h₀ := (seedWishartGram_posSemidef x y).eigenvalues_nonneg (0 : Fin 2)
  have h₁ := (seedWishartGram_posSemidef x y).eigenvalues_nonneg (1 : Fin 2)
  obtain ⟨h_trace, h_det⟩ := seedWishartGram_eigenvalues_trace_det x y
  have h_pos : 0 < l 0 * l 1 := h_det ▸ hd
  have h_pos₀ : 0 < l 0 := by by_contra! h; exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h h₁) h_pos
  have h_trace_pos : 0 < seedWishartTrace x y := h_trace.symm ▸ add_pos_of_pos_of_nonneg h_pos₀ h₁
  rw [seedWishartInvTrace, inv_div, div_le_iff₀ h_trace_pos, h_trace, h_det]
  change l 0 * l 1 ≤ l i * (l 0 + l 1)
  fin_cases i
  · change l 0 * l 1 ≤ l 0 * (l 0 + l 1)
    nlinarith [sq_nonneg (l 0)]
  · change l 0 * l 1 ≤ l 1 * (l 0 + l 1)
    nlinarith [sq_nonneg (l 1)]

theorem seedWishartInvTrace_pos (x y : Sample (Fin n)) (hd : 0 < seedWishartDet x y) :
    0 < seedWishartInvTrace x y := by
  unfold seedWishartInvTrace
  refine div_pos ?_ hd
  unfold seedWishartTrace
  rw [seedWishartDet] at hd
  by_contra! h
  have hx : ‖x‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖y‖]) (sq_nonneg _)
  rw [hx, zero_mul, zero_sub] at hd
  linarith [sq_nonneg ‖⟪sampleEquiv x, sampleEquiv y⟫_ℂ‖]

theorem seedWishartGram_posDef (x y : Sample (Fin n)) (hd : 0 < seedWishartDet x y) :
    (seedWishartGram x y).PosDef := by
  apply (seedWishartGram_posSemidef x y).isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  exact (inv_pos.mpr (seedWishartInvTrace_pos x y hd)).trans_le (seedWishartGram_eigenvalues_ge_invTrace x y hd i)

/-- The inverse trace of a nonsingular endpoint supplies a positive lower
bound for both eigenvalues at that endpoint. -/
theorem seedWishartGram_spectral_floor (x y : Sample (Fin n)) (hd : 0 < seedWishartDet x y) :
    (seedWishartGram x y - (((seedWishartInvTrace x y)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
  let A := seedWishartGram x y
  let hA := (seedWishartGram_posSemidef x y).isHermitian
  let U := (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  let m := (seedWishartInvTrace x y)⁻¹
  let S := Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  let T := Matrix.diagonal fun i ↦ ((hA.eigenvalues i - m : ℝ) : ℂ)
  have hT : T.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    exact_mod_cast sub_nonneg.mpr (seedWishartGram_eigenvalues_ge_invTrace x y hd i)
  have hAT : A = U * S * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hTS : T = S - (m : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [T, S, Matrix.diagonal, hij]
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  change (A - (m : ℂ) • 1).PosSemidef
  have h_eq : U * T * Uᴴ = A - (m : ℂ) • 1 := by
    rw [hTS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU, ← hAT]
  rw [← h_eq]
  exact hT.mul_mul_conjTranspose_same U

end PEPSProofs.ReadoutBorn
