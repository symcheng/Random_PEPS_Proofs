import PEPSProofs.CheckerboardSevenOpenLabels

/-! Pairing with the exterior state for any refreshed subgraph, including inactive sites. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)
open scoped Kronecker MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {C : Finset V}

attribute [local instance] closedLabels openLabels labelPair labelOutput

/-- Only the selected closed legs require an inactive exterior endpoint. -/
def Closed (S : Finset (seedCut (G := G) C).BoundaryEdge) (U : Finset V) : Prop :=
  ∀ e ∈ S, ∀ v : (seedCut (G := G) C).Remaining,
    (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U

set_option maxHeartbeats 900000 in
theorem purified_quotient (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (A₀ : SiteRows G D 2) (U : Finset V) (hD : 0 < D)
    (hTrace : ((seedCut (G := G) C).cutGram A₀ U).trace ≠ 0) (hc : Closed S U) :
    ∃ ψ : Input (OpenBoundary S D) (OpenBoundary S D), ‖ψ‖ = 1 ∧
      ∀ A : SiteRows G D 2, (∀ v : (seedCut (G := G) C).Remaining, A v.val = A₀ v.val) →
        partialContraction A U / partialContraction A (U \ C) =
          (∑ k, ∑ o, ∑ r, ‖∑ b, ψ (b, r) *
            (seedCut (G := G) Cᶜ).cutAmplitude A U o (reorder S D (k, b))‖ ^ 2) /
              denominator S D := by
  classical
  let c := seedCut (G := G) C
  let d := seedCut (G := G) Cᶜ
  obtain ⟨τ, hτ, hτTrace, hFactor⟩ :=
    cutState_closed_boundary_submatrix A₀ U S hD hTrace hc
  obtain ⟨ψ, hψ, hPair⟩ := exists_closedCut_purified_pairing
    (C := ClosedBoundary S D) (O := d.CutRows D 2) τ hτ hτTrace
  refine ⟨ψ, hψ, ?_⟩
  intro A hA
  let e := reorder S D
  let M := (d.cutAmplitude A U).submatrix id e
  let g := c.cutState A U
  let i (b : d.BoundaryEdge → Fin D) := b ∘ seedBoundaryEquiv C
  have hGram : c.cutGram A U = c.cutGram A₀ U := by
    simp only [cutGram, c.cutAmplitude_congr hA (fun _ ↦ Iff.rfl)]
  have hState : g = c.cutState A₀ U := by simp only [g, cutState, hGram]
  have hE : i ∘ e = (splitDimerBoundary S D).symm := by
    funext b f
    simp [i, e, reorder]
  let _ : Fintype (ClosedBoundary S D × OpenBoundary S D) := instFintypeProd _ _
  have hG : (d.cutGram A U).submatrix e e = Mᴴ * M := by
    ext x y
    simp only [M, cutGram, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, id_eq]
  have hOut : ((g.submatrix i i)ᵀ).submatrix e e =
      (((((D : ℂ) ^ S.card)⁻¹) • (1 : Matrix (ClosedBoundary S D) (ClosedBoundary S D) ℂ)) ⊗ₖ τ)ᵀ := by
    rw [← Matrix.transpose_submatrix, Matrix.submatrix_submatrix, hE, hState, hFactor]
  have hQ := seedCut_nativeRatio_cutState A U C hD
  change _ = (((g.submatrix i i)ᵀ) * d.cutGram A U).trace.re /
    (D : ℝ) ^ Fintype.card d.InternalEdge at hQ
  have hTr : ((g.submatrix i i)ᵀ * d.cutGram A U).trace =
      ((((g.submatrix i i)ᵀ).submatrix e e) * (d.cutGram A U).submatrix e e).trace := by
    rw [Matrix.submatrix_mul_equiv]
    exact (e.sum_comp _).symm
  rw [hQ, hTr, hOut, hG, Matrix.smul_kronecker, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hPair M]
  simp only [denominator, div_eq_inv_mul, mul_inv, mul_assoc]
  rw [mul_left_comm]
  rfl

theorem trace_ne_of_deleted (A : SiteRows G D 2) (U C : Finset V)
    (hne : partialContraction A (U \ C) ≠ 0) :
    ((seedCut (G := G) C).cutGram A U).trace ≠ 0 := by
  let c := seedCut (G := G) C
  have hAmp : c.cutAmplitude A (U \ C) = c.cutAmplitude A U := by
    apply c.cutAmplitude_congr (fun _ ↦ rfl)
    intro v
    have hv : v.val ∉ C := v.property
    simp [Finset.mem_sdiff, hv]
  have hGram : c.cutGram A (U \ C) = c.cutGram A U := by
    simp only [cutGram, hAmp]
  intro hn
  apply hne
  rw [seedCut_partialContraction_inactive A _ C Finset.sdiff_disjoint, hGram,
    hn, Complex.zero_re, mul_zero, zero_div]

theorem fixed_exterior (S : Finset (seedCut (G := G) C).BoundaryEdge) (hD : 0 < D)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : V → Option (Fin 2)) (U : Finset V)
    (hc : Closed S U) (z₀ : gaussianGraphSamples G D 2)
    (hne : deletionContraction q h (U \ C) z₀ ≠ 0) :
    ∃ ψ : Input (OpenBoundary S D) (OpenBoundary S D), ‖ψ‖ = 1 ∧
      ∀ z : gaussianGraphSamples G D 2, (∀ v ∉ C, z v = z₀ v) →
        deletionContraction q h U z / deletionContraction q h (U \ C) z =
          energy (testKernel S D (effectWeight q h) U z) ψ := by
  let A₀ := weightedRows (gaussianGraphRows z₀) (effectWeight q h)
  rw [deletionContraction, contraction_eq_partialContraction _ hq hq₁] at hne
  obtain ⟨ψ, hψ, he⟩ := purified_quotient S A₀ U hD (trace_ne_of_deleted A₀ U C hne) hc
  refine ⟨ψ, hψ, ?_⟩
  intro z hz
  simp only [deletionContraction, contraction_eq_partialContraction _ hq hq₁, kernel_energy]
  apply he
  intro v
  funext p i
  simp only [A₀, weightedRows, gaussianGraphRows, hz v.val v.property]

end PEPSProofs.ReadoutBorn.SevenBoundary
