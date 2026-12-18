import PEPSProofs.CheckerboardWardFamily

/-! Replace the root by an independent sample. The resulting conditional
probe mean has the same total mass as the original score. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type} {p : ℕ} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cbWardReplace {D : ℕ} (x : V) (z : gaussianGraphSamples G D p)
    (a : gaussianGraphSiteSample G D p x) : gaussianGraphSamples G D p :=
  (gaussianGraphSplit G D p x).symm (((gaussianGraphSplit G D p x) z).1, a)

theorem cbWard_replace_preserving (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (p : ℕ := 2) (D : ℕ := 6) :
    MeasurePreserving (fun w : gaussianGraphSamples G D p × gaussianGraphSiteSample G D p x ↦
      cbWardReplace x w.1 w.2)
      ((gaussianGraphLaw G D p).prod (gaussianGraphSiteLaw G D p x)) (gaussianGraphLaw G D p) := by
  let e := gaussianGraphSplit G D p x
  have hs := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) x
  exact (hs.symm e).comp ((measurePreserving_fst.comp hs).prod
    (MeasurePreserving.id (gaussianGraphSiteLaw G D p x)))

theorem cbWard_replace_root {D : ℕ} (x : V) (z : gaussianGraphSamples G D p)
    (a : gaussianGraphSiteSample G D p x) : cbWardReplace x z a x = a := by
  exact splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D p) x
    ((gaussianGraphSplit G D p x z).1, a)

theorem cbWard_replace_off {D : ℕ} (x : V) (z : gaussianGraphSamples G D p)
    (a : gaussianGraphSiteSample G D p x) (v : V) (hv : v ≠ x) :
    cbWardReplace x z a v = z v := by
  exact splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) x
    ((gaussianGraphSplit G D p x z).1, a) ⟨v, hv⟩

theorem cbWard_replace_born {D : ℕ} [NeZero D] (c : Cut G) (x : V) (H U : Finset V) (h : H → Fin p)
    (z : gaussianGraphSamples G D p) (a : gaussianGraphSiteSample G D p x) :
    bornTiltWeight (gaussianGraphRows (cbWardReplace x z a)) H (U \ (c.fullDeletion x).removed) h =
      bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h := by
  simp only [checkerboardExteriorBornWeight_eq c x (NeZero.ne D), cbWardReplace,
    MeasurableEquiv.apply_symm_apply]

theorem cbWard_replace_defect {D : ℕ} (x : V) (H : Finset V) (h : H → Fin p)
    (z : gaussianGraphSamples G D p) (a : gaussianGraphSiteSample G D p x) (v : V) (hv : v ≠ x) :
    bornDefectRows (gaussianGraphRows (cbWardReplace x z a)) H h v =
      bornDefectRows (gaussianGraphRows z) H h v := by
  funext i
  have he : gaussianGraphRows (cbWardReplace x z a) v = gaussianGraphRows z v := by
    funext t j
    simp only [gaussianGraphRows, cbWard_replace_off x z a v hv]
  simp only [bornDefectRows, he]

def cbWardRootMean {D : ℕ} (x : V) (f : gaussianGraphSamples G D p → ℝ)
    (z : gaussianGraphSamples G D p) :=
  ∫ a, f (cbWardReplace x z a) ∂gaussianGraphSiteLaw G D p x

def cbWardAtRoot (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p)
    (f : gaussianGraphSamples G 6 p → ℝ) : Prop :=
  ∀ᵐ z ∂gaussianGraphLaw G 6 p,
    Integrable (fun a ↦ f (cbWardReplace x z a)) (gaussianGraphSiteLaw G 6 p x) ∧
    cbWardProbeExpansion (h ⟨x, hm⟩) (cbWardActive c x hx H U h z)
      (cbWardFull c x hx U z) hθ keep (checkerboardInputScore c x hx H U B keep h z)
      (cbWardRootMean x f z)

theorem cbWard_root_mean (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p)
    (f : gaussianGraphSamples G 6 p → ℝ) (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (he : cbWardAtRoot c x hx H U B hm keep hθ h f) :
    let μ := gaussianGraphLaw G 6 p
    Integrable f μ ∧ Integrable (cbWardRootMean x f) μ ∧
      (∫ z, f z ∂μ) = ∫ z, cbWardRootMean x f z ∂μ := by
  intro μ
  let ν := gaussianGraphSiteLaw G 6 p x
  let r := fun p : gaussianGraphSamples G 6 p × gaussianGraphSiteSample G 6 p x ↦ cbWardReplace x p.1 p.2
  have hr : MeasurePreserving r (μ.prod ν) μ := cbWard_replace_preserving G x p
  have hi : Integrable (f ∘ r) (μ.prod ν) := by
    refine (integral_fresh_site_bound μ ν (hf.comp hr.measurable).aestronglyMeasurable
      (fun _ ↦ hn _) (cbWard_weighted_ray hp c x hx H U B hm keep hθ h).1 ?_).1
    filter_upwards [he, cbWard_inputs_ae_rows hp c x hx H U h] with z hz hd
    exact ⟨hz.1, cbWard_probe_expansion_le hp _ _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 hθ keep hz.2⟩
  refine ⟨(hr.integrable_comp hf.aestronglyMeasurable).mp hi, hi.integral_prod_left, ?_⟩
  have ha := integral_map hr.measurable.aemeasurable (hf.aestronglyMeasurable (μ := Measure.map r (μ.prod ν)))
  rw [hr.map_eq] at ha
  exact ha.trans (integral_prod _ hi)

theorem cbWard_from_root (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) (R : ℝ)
    (score : ℝ → (H → Fin p) → gaussianGraphSamples G 6 p → ℝ)
    (hmn : ∀ θ, ∀ h, Measurable (score θ h) ∧ ∀ z, 0 ≤ score θ h z)
    (he : ∀ θ, ∀ hθ : θ ∈ Set.Icc (0 : ℝ) 1, ∀ h, cbWardAtRoot c x hx H U B hm keep hθ h (score θ h))
    (hc : ∀ θ, θ ∈ Set.Icc (0 : ℝ) 1 → (∀ h, Integrable (score θ h) (gaussianGraphLaw G 6 p)) →
      cbWardMass (gaussianGraphLaw G 6 p) (cbWardMixedScore c x hx H U B keep θ) ≤
        cbWardRow keep * (R * cbWardMass (gaussianGraphLaw G 6 p) (score θ))) :
    CheckerboardWardProbeReduction c x hx H U B hm keep R p := by
  intro θ hθ
  let μ := gaussianGraphLaw G 6 p
  have hr (h) := cbWard_root_mean hp c x hx H U B hm keep hθ h (score θ h)
    (hmn θ h).1 (hmn θ h).2 (he θ hθ h)
  refine ⟨fun h ↦ cbWardRootMean x (score θ h), fun h ↦ (hr h).2.1,
    fun h ↦ (he θ hθ h).mono fun _ hz ↦ hz.2, ?_⟩
  have heq : cbWardMass μ (score θ) = cbWardMass μ (fun h ↦ cbWardRootMean x (score θ h)) :=
    Finset.sum_congr rfl fun h _ ↦ (hr h).2.2
  rw [← heq]
  exact hc θ hθ (fun h ↦ (hr h).1)

abbrev cbWardRows (c : Cut G) (x : V) (D : ℕ := 6) := D ^ (c.profile x).2 * D ^ (c.profile x).1

abbrev cbWardFresh (c : Cut G) (x : V) (D : ℕ := 6) := c.FreshEdge x → Fin D

def cbWardDenom (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V) (θ : ℝ)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :=
  θ * cbWardTrace c x hx H U h z + (1 - θ) * cbWardReference c x hx U z

theorem cbWard_root_blocks [NeZero p] (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (hm : x ∈ H) (hu : x ∈ U) (θ : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    let s := h ⟨x, hm⟩
    let T := cbWardActive c x hx H U h z
    let F := cbWardFull c x hx U z
    ∃ R : gaussianGraphSiteSample G 6 p x → Sample (Fin p × (Fin (cbWardRows c x) × cbWardFresh c x)),
      MeasurePreserving R (gaussianGraphSiteLaw G 6 p x) (law _) ∧
      (∀ a, checkerboardSliceSample c x hx s a = closedRowBlock s (R a)) ∧
      ∀ a, cbWardDenom c x hx H U θ h (cbWardReplace x z a) =
        (cbWardRows c x : ℝ) * ∑ u, gaussianProbeTrace (checkerboardRootRayBlocks s T F T θ (1 - θ) 0 u)
          (closedRowBlock u (R a)) := by
  intro s T F
  let d := c.fullDeletion x
  let K := d.cutState (bornDefectRows (gaussianGraphRows z) H h) U
  let K₀ := d.cutState (gaussianGraphRows z) U
  obtain ⟨R, hR, hs, he⟩ := checkerboardGraphRootRay_slice c x hx s K K₀ K θ (1 - θ) 0
  refine ⟨R, hR, hs, fun a ↦ ?_⟩
  let z' := cbWardReplace x z a
  have ht := checkerboardGraphRoot_fullSlice_normalized_traces c x hx H U h hm hu z'
  have ht₁ := (ht (d.cutState (bornDefectRows (gaussianGraphRows z') H h) U)).1
  have ht₂ := (ht (d.cutState (gaussianGraphRows z') U)).2
  have h₁ := checkerboardRootInputCoefficient_congr_off_root c x hx _ _ U (cbWard_replace_defect x H h z a)
  have h₂ := checkerboardRootInputCoefficient_congr_off_root c x hx (gaussianGraphRows z')
      (gaussianGraphRows z) U (by
    intro v hv
    funext i j
    simp only [z', gaussianGraphRows, cbWard_replace_off x z a v hv])
  have hx' : z' x = a := cbWard_replace_root x z a
  rw [h₁, hx'] at ht₁
  rw [h₂, hx'] at ht₂
  change θ * (checkerboardInserted c x hx (bornDefectRows (gaussianGraphRows z') H h) U).trace.re +
    (1 - θ) * (checkerboardInserted c x hx (gaussianGraphRows z') U).trace.re = _
  unfold checkerboardInserted
  have hd : θ * gaussianProbeTrace T (checkerboardSliceSample c x hx s a) +
      (1 - θ) * gaussianProbeTrace F (checkerboardFullSample c x hx a) =
      ∑ u, gaussianProbeTrace (checkerboardRootRayBlocks s T F T θ (1 - θ) 0 u)
        (closedRowBlock u (R a)) := by
    simpa only [zero_mul, add_zero] using! he a
  rw [ht₁, ht₂, ← hd, mul_add, mul_left_comm θ, mul_left_comm (1 - θ)]
  rfl

theorem cbWard_cancel_rows {k : ℕ} (hk : k = 6) (w D Q : ℝ) :
    w / ((k : ℝ) * D) ^ 2 * ((k : ℝ) ^ 2 * Q) = w * Q * (D ^ 2)⁻¹ := by
  subst k
  rw [mul_pow, div_eq_mul_inv, mul_inv]
  norm_num
  ring

theorem cbWard_root_square (hp : 1 < p) {J : Type*} [Fintype J] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) (hk : cbWardRows c x = 6)
    (keep : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p)
    (f : gaussianGraphSamples G 6 p → ℝ) (z : gaussianGraphSamples G 6 p)
    (hT : (cbWardActive c x hx H U h z).PosSemidef) (hF : (cbWardFull c x hx U z).PosSemidef)
    (ht : (cbWardActive c x hx H U h z).trace = 1) (hf : (cbWardFull c x hx U z).trace = 1)
    {b : ℝ} (hb : 0 ≤ b)
    (W : J → Matrix (Fin (cbWardRows c x)) (Fin (cbWardRows c x)) ℂ)
    (A : J → Matrix (cbWardFresh c x) (cbWardFresh c x) ℂ)
    (htr : ∀ j, if keep then (W j).trace = 0 else (A j).trace = 0)
    (hsize : b * (∑ j, ‖W j‖ ^ 2 * ‖A j‖ ^ 2 / 36) ≤ checkerboardInputScore c x hx H U B keep h z)
    (he : ∀ᵐ a ∂gaussianGraphSiteLaw G 6 p x, f (cbWardReplace x z a) =
      b / cbWardDenom c x hx H U θ h (cbWardReplace x z a) ^ 2 *
        ((cbWardRows c x : ℝ) ^ 2 * ∑ j, Complex.normSq
          (deletionRowOutput (A j) (checkerboardSliceSample c x hx (h ⟨x, hm⟩) a) * W j).trace)) :
    Integrable (fun a ↦ f (cbWardReplace x z a)) (gaussianGraphSiteLaw G 6 p x) ∧
    cbWardProbeExpansion (h ⟨x, hm⟩) (cbWardActive c x hx H U h z)
      (cbWardFull c x hx U z) hθ keep (checkerboardInputScore c x hx H U B keep h z)
      (cbWardRootMean x f z) := by
  let : NeZero p := ⟨by omega⟩
  obtain ⟨R, hR, hs, hd⟩ := cbWard_root_blocks c x hx H U hm hu θ h z
  refine cbWard_family_on_rows hp hk _ _ _ hT hF ht hf hθ keep hb W A htr hsize R hR
    (fun a ↦ f (cbWardReplace x z a)) ?_
  filter_upwards [he] with a ha
  rw [ha, hd a, hs a, cbWard_cancel_rows hk]
  rfl

end PEPSProofs.ReadoutBorn
