import PEPSProofs.ReadoutDeletionEightDimerPurifiedState
import PEPSProofs.ReadoutDeletionEightDimerActiveGram

/-! The original adjacent-pair quotient as a single squared norm with
an exterior purification independent of the two fresh tensors. -/

open Matrix
open scoped Matrix MatrixOrder Kronecker BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

namespace ReadoutGraphDimer

local instance closedDimerBoundaryFintype (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge) :
    Fintype {e : P.outside.BoundaryEdge // e ∈ S} := Subtype.fintype _

local instance openDimerBoundaryFintype (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge) :
    Fintype {e : P.outside.BoundaryEdge // e ∉ S} := Subtype.fintype _

local instance openDimerBoundaryProductFintype (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (D : ℕ) : Fintype (OpenBoundary S D × OpenBoundary S D) := instFintypeProd _ _

private def boundaryOfCutSplit (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge) :
    ClosedBoundary S D × OpenBoundary S D ≃ (P.inside.BoundaryEdge → Fin D) :=
  (splitDimerBoundary S D).symm.trans (Equiv.arrowCongr (seedBoundaryEquiv P.sites) (Equiv.refl _))

/-- The same actual inside amplitude with the cut labels ordered as
closed and open. -/
def closedOpenInsideAmplitude (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (A : SiteRows G D 2) (U : Finset V) :
    Matrix (Fin 2 × Fin 2) (ClosedBoundary S D × OpenBoundary S D) ℂ :=
  (P.activeCutAmplitude A U).submatrix id (P.boundaryOfCutSplit S)

/-- The exterior unit purification is fixed by the original outside
rows. The exact quotient for any replacement of the two inside
tensors is this one squared-norm expression. -/
theorem exists_purifiedDimerRatio (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (A₀ : SiteRows G D 2) (U : Finset V) (hU : P.sites ⊆ U)
    (hD : 0 < D) (hTrace : (P.outside.cutGram A₀ U).trace ≠ 0)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ∃ ψ : EuclideanSpace ℂ (OpenBoundary S D × OpenBoundary S D), ‖ψ‖ = 1 ∧
      ∀ A : SiteRows G D 2, (∀ v : P.outside.Remaining, A v.val = A₀ v.val) →
        partialContraction A U / partialContraction A (U \ P.sites) =
          (∑ c : ClosedBoundary S D, ∑ o : Fin 2 × Fin 2, ∑ r : OpenBoundary S D,
            ‖∑ t : OpenBoundary S D,
              ψ (t, r) * P.closedOpenInsideAmplitude S A U o (c, t)‖ ^ 2) /
              ((D : ℝ) ^ S.card * D) := by
  classical
  obtain ⟨τ, hτ, hτTrace, hFactor⟩ := cutState_closed_boundary_submatrix A₀ U S hD hTrace hClosed
  obtain ⟨ψ, hψ, hPair⟩ := exists_closedCut_purified_pairing (C := ClosedBoundary S D)
    (O := Fin 2 × Fin 2) τ hτ hτTrace
  refine ⟨ψ, hψ, ?_⟩
  intro A hA
  let e := P.boundaryOfCutSplit (D := D) S
  let M := P.closedOpenInsideAmplitude S A U
  let g := P.outside.cutState A U
  let i (b : P.inside.BoundaryEdge → Fin D) := b ∘ seedBoundaryEquiv P.sites
  have hGram : P.outside.cutGram A U = P.outside.cutGram A₀ U := by
    simp only [cutGram, P.outside.cutAmplitude_congr hA (fun _ ↦ Iff.rfl)]
  have hState : g = P.outside.cutState A₀ U := by simp only [g, cutState, hGram]
  have hE : i ∘ e = (splitDimerBoundary S D).symm := by
    funext b f
    simp [i, e, boundaryOfCutSplit]
  let _ : Fintype (ClosedBoundary S D × OpenBoundary S D) := instFintypeProd _ _
  have hG : (P.inside.cutGram A U).submatrix e e = Mᴴ * M := by
    rw [P.inside_cutGram_eq_active A U hU]
    ext x y
    simp only [M, closedOpenInsideAmplitude, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, id_eq]
    rfl
  have hOut : ((g.submatrix i i)ᵀ).submatrix e e =
      (((((D : ℂ) ^ S.card)⁻¹) • (1 : Matrix (ClosedBoundary S D) (ClosedBoundary S D) ℂ)) ⊗ₖ τ)ᵀ := by
    rw [← Matrix.transpose_submatrix, Matrix.submatrix_submatrix, hE, hState, hFactor]
  have hQ := seedCut_nativeRatio_cutState A U P.sites hD
  change _ = (((g.submatrix i i)ᵀ) * P.inside.cutGram A U).trace.re /
    (D : ℝ) ^ Fintype.card P.inside.InternalEdge at hQ
  rw [hQ, P.internalEdge_card, pow_one]
  have hTr : ((g.submatrix i i)ᵀ * P.inside.cutGram A U).trace =
      ((((g.submatrix i i)ᵀ).submatrix e e) * (P.inside.cutGram A U).submatrix e e).trace := by
    rw [Matrix.submatrix_mul_equiv]
    exact (e.sum_comp _).symm
  rw [hTr, hOut, hG, Matrix.smul_kronecker, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hPair M]
  simp only [div_eq_inv_mul, mul_inv, mul_assoc, mul_comm (D : ℝ)⁻¹]
  rfl

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn
