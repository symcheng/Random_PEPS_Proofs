import PEPSProofs.CheckerboardMixedSpectatorFreshMarginal

/-! Represent the reference-side rotation at a spectator by an ordinary full-row rotation. -/

open Matrix QICLean.ComplexGaussian
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints
private abbrev ParentSpectator (c : Cut G) (x : V) (v : ChildSpectator c x) :=
  c.beforeDeletion (c.fullDeletion x) x rfl v.val
private abbrev ActiveSpectator (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}
private abbrev MixedSample (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v

def emptySpectatorHistory (V : Type*) (p : ℕ) : (∅ : Finset V) → Fin p :=
  fun i ↦ False.elim (Finset.notMem_empty _ i.property)

theorem empty_spectator_lift (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (v : ChildSpectator c x) (W : unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ) :
    ∃ W₀ : checkerboardMixedSpectatorUnitary c x ∅ D p v,
      (checkerboardMixedSpectatorPair c x hx ∅ (emptySpectatorHistory V p) v W₀).2 =
        c.spectatorLiftUnitary (c.fullDeletion x) x hx rfl v.val W := by
  classical
  have e : checkerboardMixedSpectatorUnitary c x ∅ D p v =
      ↥(unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ) := by
    simp [checkerboardMixedSpectatorUnitary, ParentSpectator]
  refine ⟨cast e.symm W, Subtype.ext ?_⟩
  rw [checkerboardMixedSpectatorPair_ordinary_born_lift _ _ _ _ _ _ (Finset.notMem_empty _) e,
    cast_cast, cast_eq]
  exact (c.spectatorLiftUnitary_val (c.fullDeletion x) x hx rfl v.val W).symm

theorem checkerboardMixedSpectatorPair_first_eq_empty_born (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x)
    (W : checkerboardMixedSpectatorUnitary c x H D p v) :
    ∃ W₀ : checkerboardMixedSpectatorUnitary c x ∅ D p v,
      (checkerboardMixedSpectatorPair c x hx ∅ (emptySpectatorHistory V p) v W₀).2 =
        (checkerboardMixedSpectatorPair c x hx H h v W).1 := by
  classical
  have he : ∃ U : unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ,
      c.spectatorLiftUnitary (c.fullDeletion x) x hx rfl v.val U =
        (checkerboardMixedSpectatorPair c x hx H h v W).1 := by
    dsimp only [checkerboardMixedSpectatorPair]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨U, hU⟩ := he
  rw [← hU]
  exact empty_spectator_lift c x hx v U

omit [Fintype V] in
theorem emptySpectatorHistory_rows (A : SiteRows G D p) :
    bornDefectRows A ∅ (emptySpectatorHistory V p) = A := by
  funext v s i
  simp [bornDefectRows]

theorem checkerboardMixedReference_as_empty_history (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (Q : MixedSample c x H D p) :
    ∃ Q₀ : MixedSample c x ∅ D p, ∀ z : gaussianGraphSamples G D p,
      (checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)).1 =
        (checkerboardMixedRotatedCavityArrays c x hx ∅ (emptySpectatorHistory V p) (Q₀, z)).2 := by
  classical
  choose Q₀ hQ using fun v ↦ checkerboardMixedSpectatorPair_first_eq_empty_born c x hx H h v (Q v)
  refine ⟨Q₀, fun z ↦ ?_⟩
  simp only [checkerboardMixedRotatedCavityArrays, hQ, emptySpectatorHistory_rows]

def checkerboardMixedRotatedReferenceMarginal (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (Q : MixedSample c x H D p)
    (z : gaussianGraphSamples G D p) (U : ActiveSpectator c x) :=
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let e := (c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
  checkerboardChildMarginal c x hx (partialTraceRight ((M.1 U).submatrix e e))

/-- The fully traced reference cavity has the same fresh marginal for
every mixed spectator rotation, including rotations on a single physical slice. -/
theorem checkerboardMixedReference_freshMarginal_eq_unrotated [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (Q : MixedSample c x H D p) (z : gaussianGraphSamples G D p) (U : ActiveSpectator c x) :
    partialTraceRight (checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U) =
      partialTraceRight (checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows z) U.val)) := by
  obtain ⟨Q₀, he⟩ := checkerboardMixedReference_as_empty_history c x hx H h Q
  have hr : checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U =
      checkerboardMixedRotatedChildBornMarginal c x hx ∅ (emptySpectatorHistory V p) Q₀ z U := by
    simp only [checkerboardMixedRotatedReferenceMarginal, checkerboardMixedRotatedChildBornMarginal, he]
  rw [hr, checkerboardMixedRotatedBorn_freshMarginal_eq_unrotated c x hx _ _ hD hp]
  rw [emptySpectatorHistory_rows]

open MeasureTheory

/-- All three denominators of the measured-root cross term are insensitive
to the spectator rotations on the same tensor sample. -/
theorem checkerboardMixedRoot_readouts [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) (s : Fin p)
    (z : gaussianGraphSamples G D p) (U U₀ U' : ActiveSpectator c x)
    (Q : MixedSample c x H D p) (r : gaussianGraphSiteSample G D p x) :
    let d := c.fullDeletion x
    let A := gaussianGraphRows z
    let B := bornDefectRows A H h
    let K := checkerboardRootInputCoefficient c x hx
    let T := checkerboardMixedRotatedChildBornMarginal c x hx H h Q z
    let T₀ := checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U₀
    let g := checkerboardSliceSample c x hx s r
    let g₀ := checkerboardFullSample c x hx r
    (deletionRowOutput (partialTraceRight (T U)) g).trace.re =
      gaussianProbeTrace (K (d.cutState B U.val)) g ∧
    (deletionRowOutput (partialTraceRight T₀) g₀).trace.re =
      gaussianProbeTrace (K (d.cutState A U₀.val)) g₀ ∧
    (deletionRowOutput (partialTraceRight (T U')) g).trace.re =
      gaussianProbeTrace (K (d.cutState B U'.val)) g := by
  intro d A B K T T₀ g g₀
  have h₁ : 0 < D ^ (c.profile x).2 * D ^ (c.profile x).1 := by positivity
  have h₂ : 0 < p * D ^ (c.profile x).2 * D ^ (c.profile x).1 := by positivity
  have hT := checkerboardMixedRotatedBorn_freshMarginal_eq_unrotated c x hx H h hD hp Q z
  have h₀ := checkerboardMixedReference_freshMarginal_eq_unrotated c x hx H h hD hp Q z U₀
  rw [checkerboardBath_readout_eq_gaussianProbeTrace h₁ g (T U),
    checkerboardBath_readout_eq_gaussianProbeTrace h₂ g₀ T₀,
    checkerboardBath_readout_eq_gaussianProbeTrace h₁ g (T U')]
  simp only [T, T₀, hT, h₀, K, checkerboardRootInputCoefficient, A, B, d, and_self]

theorem gaussianRay_mass_of_transport {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    {ρ : Measure Ω} {R : Ω → Sample J} (hR : MeasurePreserving R ρ (law J))
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {Y : Ω → ℝ}
    (he : ∀ r, Y r = checkerboardGaussianRayReadout w (R r)) {t : ℝ} (ht : 0 ≤ t) :
    checkerboardRayMass ρ Y t = checkerboardGaussianRayNormalizer w t := by
  simpa only [checkerboardRayMass, mul_one, integral_const, probReal_univ, one_smul] using
    checkerboardGraphSpectral_tilt_reindex hR w hw he ht (fun _ ↦ 1) measurable_const

def checkerboardMixedRootRay (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (s : Fin p)
    (z : gaussianGraphSamples G D p) (U U₀ U' : ActiveSpectator c x)
    (α β γ : ℝ) (Q : MixedSample c x H D p) (r : gaussianGraphSiteSample G D p x) :=
  let T := checkerboardMixedRotatedChildBornMarginal c x hx H h Q z
  let T₀ := checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U₀
  let g := checkerboardSliceSample c x hx s r
  let g₀ := checkerboardFullSample c x hx r
  α * (deletionRowOutput (partialTraceRight (T U)) g).trace.re +
    β * (deletionRowOutput (partialTraceRight T₀) g₀).trace.re +
    γ * (deletionRowOutput (partialTraceRight (T U')) g).trace.re

/-- A common Gaussian diagonalization of all spectator rotations.
The weights include every unused physical row of the reference readout. -/
theorem checkerboardMixedRootRay_spectral [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) (s : Fin p)
    (z : gaussianGraphSamples G D p) (U U₀ U' : ActiveSpectator c x)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let k := D ^ (c.profile x).2 * D ^ (c.profile x).1
    let I := c.FreshEdge x → Fin D
    let J := Fin k × (I × Fin p)
    ∃ (μ : Fin p → I → ℝ) (R : gaussianGraphSiteSample G D p x → Sample J),
      MeasurePreserving R (gaussianGraphSiteLaw G D p x) (law J) ∧
      (∀ u i, 0 ≤ μ u i) ∧
      ∀ Q : MixedSample c x H D p,
        let Y := checkerboardMixedRootRay c x hx H h s z U U₀ U' α β γ Q
        let w := fun q : J ↦ μ q.2.2 q.2.1
        (∀ r, Y r = checkerboardGaussianRayReadout w (R r)) ∧
        ∀ t : ℝ, 0 ≤ t → checkerboardRayMass (gaussianGraphSiteLaw G D p x) Y t =
          checkerboardGaussianRayNormalizer w t ∧
          (k : ℝ) * ∑ i, (1 - checkerboardRayCovariance (μ s) t i) ≤
            -t * deriv (checkerboardGaussianRayNormalizer w) t / checkerboardGaussianRayNormalizer w t := by
  intro k I J
  let d := c.fullDeletion x
  let A := gaussianGraphRows z
  let B := bornDefectRows A H h
  obtain ⟨μ, R, hR, hμ, he⟩ := checkerboardGraphRootRay_spectral c x hx s
    (d.cutState B U.val) (d.cutState A U₀.val) (d.cutState B U'.val)
    (d.cutState_posSemidef _ _) (d.cutState_posSemidef _ _) (d.cutState_posSemidef _ _) hα hβ hγ
  refine ⟨μ, R, hR, hμ, ?_⟩
  intro Q Y w
  have hr : ∀ r, Y r = checkerboardGaussianRayReadout w (R r) := by
    intro r
    obtain ⟨h₁, h₂, h₃⟩ := checkerboardMixedRoot_readouts c x hx H h hD hp s z U U₀ U' Q r
    simp only [Y, checkerboardMixedRootRay, h₁, h₂, h₃]
    exact he r
  exact ⟨hr, fun t ht ↦ ⟨gaussianRay_mass_of_transport hR (fun _ ↦ hμ _ _) hr ht,
    checkerboardGraphRootRay_retained_deficits c x s μ hμ ht⟩⟩

end PEPSProofs.ReadoutBorn
