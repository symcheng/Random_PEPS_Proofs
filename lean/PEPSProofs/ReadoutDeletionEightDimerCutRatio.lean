import PEPSProofs.ReadoutSeedCutMatrix
import PEPSProofs.ReadoutModel

/-! Exact native PEPS block quotient against its outside trace-one
state, with the original noisy exterior weights. -/

open ManyBody (Edge)
open scoped Matrix BigOperators ComplexOrder MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Put the Gram of the exterior factor on the same index space as
the inside Gram before taking the trace. -/
theorem readoutProduct_trace_swap {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (A : Matrix I J ℂ) (B : Matrix K J ℂ) :
    ((A * Bᵀ)ᴴ * (A * Bᵀ)).trace = ((Bᴴ * B)ᵀ * (Aᴴ * A)).trace := by
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [show Bᵀ * (Bᵀᴴ * Aᴴ * A) = (Bᵀ * Bᵀᴴ) * (Aᴴ * A) by simp only [Matrix.mul_assoc]]
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul]

/-- The exact block insertion quotient on the same PEPS tensors is
the inside Gram paired with the normalized exterior state. -/
theorem seedCut_nativeRatio_cutState (A : SiteRows G D p) (U S : Finset V) (hD : 0 < D) :
    let c := seedCut (G := G) S
    let d := seedCut (G := G) Sᶜ
    let i : (d.BoundaryEdge → Fin D) → (c.BoundaryEdge → Fin D) :=
      fun b ↦ b ∘ seedBoundaryEquiv S
    partialContraction A U / partialContraction A (U \ S) =
      (((c.cutState A U).submatrix i i)ᵀ * d.cutGram A U).trace.re /
        (D : ℝ) ^ Fintype.card d.InternalEdge := by
  classical
  intro c d i
  let B := seedCutExteriorMatrix A U S
  let C := d.cutAmplitude A U
  have hA : c.cutAmplitude A (U \ S) = c.cutAmplitude A U := by
    apply c.cutAmplitude_congr (fun _ ↦ rfl)
    intro v
    have hv : v.val ∉ S := v.property
    simp [Finset.mem_sdiff, hv]
  have hG : c.cutGram A (U \ S) = c.cutGram A U := by simp only [cutGram, hA]
  have hB : Bᴴ * B = (c.cutGram A U).submatrix i i := by
    ext x y
    simp only [B, i, c, seedCutExteriorMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, cutGram]
  have hTraceC : (c.cutGram A U).trace = (((c.cutGram A U).trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · exact ((Complex.nonneg_iff.mp (c.cutGram_posSemidef A U).trace_nonneg).2).symm
  have hState : (((c.cutState A U).submatrix i i)ᵀ * d.cutGram A U).trace.re =
      ((Bᴴ * B)ᵀ * (Cᴴ * C)).trace.re / (c.cutGram A U).trace.re := by
    change (((c.cutGram A U).trace⁻¹ • ((c.cutGram A U).submatrix i i))ᵀ * d.cutGram A U).trace.re = _
    rw [← hB, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, hTraceC, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
    rfl
  have hCon : partialContraction A U =
      ((Bᴴ * B)ᵀ * (Cᴴ * C)).trace.re / (D : ℝ) ^ Fintype.card (Edge G) := by
    rw [seedCut_partialContraction_matrix, readoutProduct_trace_swap]
  rw [hCon, seedCut_partialContraction_inactive A _ S Finset.sdiff_disjoint, ← show
    c.cutGram A U = _ from hG.symm, hState]
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp [hD0]
  rfl

/-- Fully traced inserted sites are unscaled. The noisy weights on
the original outside sites are absorbed exactly in the exterior
tensor rows before forming the conditional block quotient. -/
theorem readout_nativeRatio_cutState (A : SiteRows G D 2) (U S : Finset V)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : V → Option (Fin 2))
    (hD : 0 < D) :
    let A' := weightedRows A (effectWeight q h)
    let c := seedCut (G := G) S
    let d := seedCut (G := G) Sᶜ
    let i : (d.BoundaryEdge → Fin D) → (c.BoundaryEdge → Fin D) :=
      fun b ↦ b ∘ seedBoundaryEquiv S
    contraction A q h U / contraction A q h (U \ S) =
      (((c.cutState A' U).submatrix i i)ᵀ * d.cutGram A' U).trace.re /
        (D : ℝ) ^ Fintype.card d.InternalEdge := by
  rw [contraction_eq_partialContraction A hq hq₁, contraction_eq_partialContraction A hq hq₁]
  exact seedCut_nativeRatio_cutState (weightedRows A (effectWeight q h)) U S hD

end PEPSProofs.ReadoutBorn
