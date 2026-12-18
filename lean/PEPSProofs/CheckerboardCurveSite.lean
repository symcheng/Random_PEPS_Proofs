import PEPSProofs.CheckerboardCurveEndpoints

/-! Resample just the root. The full denominator uses the same Gaussian draw as the retained rows. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (numberedObservable Direction)
open CheckerboardStar (spectators)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

theorem cbCurve_site_reference {d p : ℕ} [NeZero d] [NeZero p] (hu : x ∈ U) (z : gaussianGraphSamples G d p)
    (u : gaussianGraphSiteSample G d p x) :
    cbWardReference c x hx U (cbWardReplace x z u) / cbWardRows c x d =
      cbCurveRead (cbWardFull c x hx U z)ᵀ (checkerboardFullSample c x hx u) := by
  have hd := NeZero.pos d
  let z' := cbWardReplace x z u
  have he := checkerboardInsertion_trace_fullSample c x hx U hu z'
    ((c.fullDeletion x).cutState (gaussianGraphRows z') U)
  have ha := checkerboardRootInputCoefficient_congr_off_root c x hx (gaussianGraphRows z')
      (gaussianGraphRows z) U (by
    intro v hv
    funext i j
    simp only [z', gaussianGraphRows, cbWard_replace_off x z u v hv])
  rw [cbCurveRead, cbCurve_probe, Matrix.transpose_transpose, cbWardFull, cbWardInput, ← ha]
  unfold cbWardReference checkerboardInserted
  rw [he, show z' x = u from cbWard_replace_root x z u,
    mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem cbCurve_site_blocks {p : ℕ} [NeZero p] (hm : x ∈ H) (hu : x ∈ U)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    let j := h ⟨x, hm⟩
    let F := cbWardFull c x hx U z
    ∃ R : gaussianGraphSiteSample G 6 p x → Sample (Fin p × (Fin (cbWardRows c x) × cbWardFresh c x)),
      MeasurePreserving R (gaussianGraphSiteLaw G 6 p x) (law _) ∧
      (∀ a, checkerboardSliceSample c x hx j a = closedRowBlock j (R a)) ∧
      ∀ a, cbCurveRead Fᵀ (checkerboardFullSample c x hx a) = closedTracedProbe F (R a) := by
  intro j F
  obtain ⟨R, hR, hslice, he⟩ := cbWard_root_blocks c x hx H U hm hu 0 h z
  refine ⟨R, hR, hslice, fun a ↦ ?_⟩
  have hr := he a
  simp only [cbWardDenom, zero_mul, sub_zero, one_mul, zero_add, checkerboardRootRayBlocks,
    zero_smul, add_zero, ite_self] at hr
  unfold F
  rw [← cbCurve_site_reference c x hx U hu z a, hr,
    mul_div_cancel_left₀ _ (by unfold cbWardRows; positivity), closedTracedProbe_eq_closedWeightedProbe]
  simp only [closedWeightedProbe, gaussianProbeTrace, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]

theorem cbCurve_site_slice_rotation {d p : ℕ} (z : gaussianGraphSamples G d p) (j : Fin p)
    (F : Matrix (cbWardFresh c x d) (cbWardFresh c x d) ℂ)
    (W : unitaryGroup (Fin (cbWardRows c x d)) ℂ) :
    ∃ R : gaussianGraphSiteSample G d p x → gaussianGraphSiteSample G d p x,
      MeasurePreserving R (gaussianGraphSiteLaw G d p x) (gaussianGraphSiteLaw G d p x) ∧
      ∀ u, cbCurveRead F (checkerboardFullSample c x hx (R u)) =
          cbCurveRead F (checkerboardFullSample c x hx u) ∧
        ∀ A, deletionRowOutput A (checkerboardSliceSample c x hx j (R u)) =
          W.valᴴ * deletionRowOutput A (checkerboardSliceSample c x hx j u) * W.val := by
  refine ⟨_, checkerboardRootSliceAction_measurePreserving (D := d) c x hx j (star W), fun u ↦ ?_⟩
  let y := cbWardReplace x z u
  have hr : checkerboardGraphRootHaarAction c x hx j W y x =
      checkerboardRootSliceAction c x hx j (star W) (y x) := splitFreshVertex_symm_root x _
  have hy : y x = u := cbWard_replace_root x z u
  have ht := checkerboardGraphRootHaarAction_full_trace c x hx j W y F
  rw [hr, hy] at ht
  refine ⟨congrArg Complex.re ht, fun A ↦ ?_⟩
  have ha := checkerboardGraphRootHaarAction_slice_output c x hx j W y A
  dsimp only at ha
  rw [hr, hy] at ha
  exact ha

open FrontierFive.Cut (rotateEndpointSample rotateEndpointSample_coordinate)

theorem cbCurve_site_full_rotation {d p : ℕ}
    (F : Matrix (cbWardFresh c x d) (cbWardFresh c x d) ℂ)
    (W : unitaryGroup (Fin ((p * d ^ (c.profile x).2) * d ^ (c.profile x).1)) ℂ) :
    ∃ R : gaussianGraphSiteSample G d p x → gaussianGraphSiteSample G d p x,
      MeasurePreserving R (gaussianGraphSiteLaw G d p x) (gaussianGraphSiteLaw G d p x) ∧
      ∀ u, cbCurveRead F (checkerboardFullSample c x hx (R u)) =
          cbCurveRead F (checkerboardFullSample c x hx u) ∧
        ∀ A, deletionRowOutput A (checkerboardFullSample c x hx (R u)) =
          W.valᴴ * deletionRowOutput A (checkerboardFullSample c x hx u) * W.val := by
  let n := (p * d ^ (c.profile x).2) * d ^ (c.profile x).1
  have hE : ∃ E : gaussianGraphSiteSample G d p x ≃ₗᵢ[ℝ] Sample (Fin n × cbWardFresh c x d),
      ∀ u, E u = checkerboardFullSample c x hx u := by
    refine ⟨?_, ?_⟩
    swap
    intro u
    unfold checkerboardFullSample
    rfl
  obtain ⟨E, he⟩ := hE
  let R := E.trans ((rotateEndpointSample (star W)).trans E.symm)
  refine ⟨R, ⟨R.continuous.measurable, ProbabilityTheory.stdGaussian_map _⟩, fun u ↦ ?_⟩
  have hr : deletionGaussianRows (checkerboardFullSample c x hx (R u)) =
      W.valᴴ * deletionGaussianRows (checkerboardFullSample c x hx u) := by
    rw [← he, ← he]
    simp only [R, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    ext i j
    exact rotateEndpointSample_coordinate (star W) (E u) i j
  have ha (A : Matrix (cbWardFresh c x d) (cbWardFresh c x d) ℂ) :
      deletionRowOutput A (checkerboardFullSample c x hx (R u)) =
        W.valᴴ * deletionRowOutput A (checkerboardFullSample c x hx u) * W.val := by
    simp only [deletionRowOutput, hr, Matrix.conjTranspose_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose]
  refine ⟨?_, ha⟩
  rw [cbCurveRead, ha, Matrix.trace_mul_cycle, show W.val * W.valᴴ = 1 from
    Unitary.coe_mul_star_self W, Matrix.one_mul, cbCurveRead]

theorem cbCurve_pull_mean {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {R : Ω → Ξ} (hR : MeasurePreserving R μ ν)
    {f : Ξ → ℝ} {C : ℝ} (h : Integrable f ν ∧ (∫ z, f z ∂ν) ≤ C) :
    Integrable (fun z ↦ f (R z)) μ ∧ (∫ z, f (R z) ∂μ) ≤ C := by
  refine ⟨hR.integrable_comp_of_integrable h.1, ?_⟩
  have hi : Integrable f (μ.map R) := hR.map_eq.symm ▸ h.1
  rw [← integral_map hR.measurable.aemeasurable hi.aestronglyMeasurable, hR.map_eq]
  exact h.2

end PEPSProofs.ReadoutBorn
