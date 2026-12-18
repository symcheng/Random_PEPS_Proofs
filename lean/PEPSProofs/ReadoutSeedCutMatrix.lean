import PEPSProofs.ReadoutSeedPurification
import PEPSProofs.ReadoutSeedInactiveGram

/-! Matrix form of the native seed contraction and the exact normalization of
the block-deleted denominator. -/

open ManyBody (Edge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

def seedCutExteriorMatrix (A : SiteRows G D p) (U S : Finset V) :
    Matrix ((seedCut (G := G) S).CutRows D p) ((seedCut (G := G) Sᶜ).BoundaryEdge → Fin D) ℂ :=
  ((seedCut (G := G) S).cutAmplitude A U).submatrix id
    (fun b ↦ b ∘ seedBoundaryEquiv S)

set_option maxHeartbeats 1000000 in
theorem seedCut_partialContraction_matrix (A : SiteRows G D p) (U S : Finset V) :
    let M := (seedCut (G := G) Sᶜ).cutAmplitude A U * (seedCutExteriorMatrix A U S)ᵀ
    partialContraction A U = (Mᴴ * M).trace.re / (D : ℝ) ^ Fintype.card (Edge G) := by
  classical
  dsimp only
  rw [seedCut_partialContraction_amplitude A U S,
    Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq]
  let c := seedCut (G := G) S
  let d := seedCut (G := G) Sᶜ
  let P (v : V) := Fin p ⊕ SiteIndex G D v
  let eS : S ≃ d.Remaining := Equiv.subtypeEquivRight fun _ ↦ by simp [d, seedCut]
  let e : ((v : V) → P v) ≃ d.CutRows D p × c.CutRows D p :=
    (Equiv.piEquivPiSubtypeProd (fun v ↦ v ∈ S) P).trans
      ((Equiv.piCongrLeft' (fun v : S ↦ P v.val) eS).prodCongr (Equiv.refl _))
  let _ : Fintype (d.CutRows D p × c.CutRows D p) := instFintypeProd _ _
  have he (σ : (v : V) → P v) :
      e σ = (fun v : d.Remaining ↦ σ v.val, fun v : c.Remaining ↦ σ v.val) := rfl
  have hσ (σ : d.CutRows D p × c.CutRows D p) :
      (fun v : d.Remaining ↦ e.symm σ v.val) = σ.1 ∧
        (fun v : c.Remaining ↦ e.symm σ v.val) = σ.2 := by
    have h := he (e.symm σ)
    rw [Equiv.apply_symm_apply] at h
    exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
  congr 1
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(hσ (s, t)).1, (hσ (s, t)).2, Complex.normSq_eq_norm_sq]
  congr 2
  let eB := Equiv.arrowCongr (seedBoundaryEquiv (G := G) S) (Equiv.refl (Fin D))
  change (∑ b : c.BoundaryEdge → Fin D, d.cutAmplitude A U s (eB b) * c.cutAmplitude A U t b) =
    (d.cutAmplitude A U * (seedCutExteriorMatrix A U S)ᵀ) s t
  rw [Matrix.mul_apply, ← eB.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  simp only [seedCutExteriorMatrix, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  have hb : eB b ∘ seedBoundaryEquiv (G := G) S = b := by
    funext j
    change b ((seedBoundaryEquiv S).symm (seedBoundaryEquiv S j)) = b j
    rw [Equiv.symm_apply_apply]
  rw [hb]

private theorem seedTrace_mul_of_gram_scalar {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    (A : Matrix I J ℂ) (B : Matrix K J ℂ) (r : ℝ)
    (h : Aᴴ * A = (r : ℂ) • 1) :
    (((A * Bᵀ)ᴴ * (A * Bᵀ)).trace).re = r * (Bᴴ * B).trace.re := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Bᵀᴴ Aᴴ, ← Matrix.mul_assoc Aᴴ A, h, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  simp only [Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem seedCut_partialContraction_inactive (A : SiteRows G D p) (U S : Finset V) (hU : Disjoint U S) :
    partialContraction A U =
      (D : ℝ) ^ Fintype.card (seedCut (G := G) Sᶜ).InternalEdge *
        ((seedCut (G := G) S).cutGram A U).trace.re / (D : ℝ) ^ Fintype.card (Edge G) := by
  classical
  let c := seedCut (G := G) S
  let d := seedCut (G := G) Sᶜ
  let r : ℝ := (D : ℝ) ^ Fintype.card d.InternalEdge
  have hInactive (v : d.Remaining) : v.val ∉ U := by
    intro h
    have hv : v.val ∈ S := by simpa [d, seedCut] using v.property
    exact Finset.disjoint_left.mp hU h hv
  have hG : (d.cutAmplitude A U)ᴴ * d.cutAmplitude A U = (r : ℂ) • 1 := by
    simpa only [cutGram, r, Complex.ofReal_pow, Complex.ofReal_natCast] using seedCut_inactive_cutGram d A U hInactive
  have htrace : ((seedCutExteriorMatrix A U S)ᴴ * seedCutExteriorMatrix A U S).trace.re =
      (c.cutGram A U).trace.re := by
    simp only [Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq, seedCutExteriorMatrix,
      cutGram, Matrix.submatrix_apply, id_eq]
    let e := Equiv.arrowCongr (seedBoundaryEquiv (G := G) S) (Equiv.refl (Fin D))
    exact e.symm.sum_comp (fun b ↦ ∑ i, ‖c.cutAmplitude A U i b‖ ^ 2)
  rw [seedCut_partialContraction_matrix A U S, seedTrace_mul_of_gram_scalar _ _ r hG, htrace]

end PEPSProofs.ReadoutBorn
