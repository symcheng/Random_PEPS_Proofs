import PEPSProofs.CheckerboardRootHaarSpectatorIntegrability

/-! Joint measurability and Haar averaging for the weighted measured-root cross term. -/

open MeasureTheory
noncomputable section
namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

private theorem measurable_weighted_root_cavity
    {A B Z R M : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    [MeasurableSpace R] [MeasurableSpace M]
    (w : Z → ℝ) (z : Z → R) (rotate : A × R → R) (cavities : B × Z → M × M)
    (eval : R → M → M → ℝ) (hw : Measurable w) (hz : Measurable z)
    (hrotate : Measurable rotate) (hcavities : Measurable cavities)
    (heval : Measurable (fun a : R × (M × M) ↦ eval a.1 a.2.1 a.2.2)) :
    Measurable (fun a : (A × B) × Z ↦
      w a.2 * eval (rotate (a.1.1, z a.2)) (cavities (a.1.2, a.2)).1 (cavities (a.1.2, a.2)).2) := by
  exact (hw.comp measurable_snd).mul (heval.comp
    ((hrotate.comp ((measurable_fst.comp measurable_fst).prodMk (hz.comp measurable_snd))).prodMk
      (hcavities.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev SpectatorActivity (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}

set_option maxHeartbeats 850000 in
/-- The retained root rotation and the mixed spectator rotations can be integrated jointly. -/
theorem measurable_checkerboardWeightedRootSpectatorSignedTerm
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (s : Fin p)
    (U U' : SpectatorActivity c x) (q : c.ContactCoordinate x D) :
    Measurable (checkerboardWeightedRootSpectatorSignedTerm c x hx H h s U U' q) := by
  unfold checkerboardWeightedRootSpectatorSignedTerm
  exact measurable_weighted_root_cavity
    (fun z ↦ bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h)
    (fun z : gaussianGraphSamples G D p ↦ z x)
    (fun a ↦ checkerboardRootSliceAction c x hx s (star a.1) a.2)
    (checkerboardMixedRotatedCavityArrays (D := D) c x hx H h)
    (checkerboardGraphMeasuredSignedFunctional c x hx s U U' U q)
    (measurable_gaussianGraph_bornTiltWeight H (U.val \ (c.fullDeletion x).removed) h)
    (measurable_pi_apply x)
    (measurable_checkerboardRootSliceAction_joint c x hx s)
    (measurable_checkerboardMixedRotatedCavityArrays c x hx H h)
    (measurable_checkerboardGraphMeasuredSignedFunctional c x hx s U U' U q)

/-- On the actual measured active branch, the weighted signed term
agrees exactly with its averaged joint root and spectator rotation. -/
theorem checkerboardRootSpectator_weighted_signed_integral_measured [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : SpectatorActivity c x) (hxU : x ∈ U.val) (q : c.ContactCoordinate x D)
    (hp : 1 < p) (hk : 2 < D ^ (c.profile x).2 * D ^ (c.profile x).1) :
    let ν := checkerboardRootSpectatorHaarLaw c x H D p
    let μ := gaussianGraphLaw G D p
    let f := checkerboardWeightedGraphSignedTerm c x hx H h U U' q
    let g := checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' q
    Integrable g (ν.prod μ) ∧ (∫ a, g a ∂ν.prod μ) = ∫ z, f z ∂μ := by
  exact checkerboardRootSpectator_weighted_signed_integral c x hx H h hxH U U' hxU q
    (checkerboardWeightedGraphSignedTerm_integrable_measured c x hx H h hxH U U' hxU q hp hk)
    (measurable_checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' q).aestronglyMeasurable

/-- The joint Haar expectation can be taken for a fixed Gaussian draw
before taking the expectation of the resulting function. -/
theorem checkerboardRootSpectator_weighted_signed_Haar_first [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : SpectatorActivity c x) (hxU : x ∈ U.val) (q : c.ContactCoordinate x D)
    (hp : 1 < p) (hk : 2 < D ^ (c.profile x).2 * D ^ (c.profile x).1) :
    let ν := checkerboardRootSpectatorHaarLaw c x H D p
    let μ := gaussianGraphLaw G D p
    let f := checkerboardWeightedGraphSignedTerm c x hx H h U U' q
    let g := checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' q
    Integrable (fun z ↦ ∫ b, g (b, z) ∂ν) μ ∧
      (∫ z, ∫ b, g (b, z) ∂ν ∂μ) = ∫ z, f z ∂μ := by
  intro ν μ f g
  obtain ⟨hInt, hEq⟩ := checkerboardRootSpectator_weighted_signed_integral_measured
    c x hx H h hxH U U' hxU q hp hk
  exact ⟨hInt.integral_prod_right, (integral_prod_symm g hInt).symm.trans hEq⟩

end PEPSProofs.ReadoutBorn
