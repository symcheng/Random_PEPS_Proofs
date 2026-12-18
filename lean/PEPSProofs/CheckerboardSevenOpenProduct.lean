import PEPSProofs.CheckerboardSevenOpenSite

/-! Split every open edge of the original weighted graph while summing the closed ones. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {B K R : Type*}
  [Fintype B] [Fintype K] [Fintype R]

theorem active_edge (v : c.Remaining) (t : IncidentEdge G v.val)
    (L : K → B → c.BoundaryEdge → Fin D) (f : B → Fin D)
    (hl : ∀ k b η, c.cutAtSite v η (L k b) t = f b)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v.val ∈ U)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    moment (gaussianGraphLaw G D 2) (kernel c L s w U) r ψ ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) *
        moment (gaussianGraphLaw G D 2) (kernel c L s w U) r (slice f ψ i) := by
  classical
  have he := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 2) v.val).symm
    (gaussianGraphSplit G D 2 v.val)
  refine by_site (kernel_measurable L s w U) he f r ψ ?_
  intro y
  have hg : MeasurePreserving sampleEquiv (gaussianGraphSiteLaw G D 2 v.val)
      (stdGaussian (EuclideanSpace ℂ (Index G D v.val))) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  exact active_integral f (indexTag t) (coefficient v L s w U y)
    (coefficient_support v t L f hl s w U y) hg (kernel_expand v L s w U hv y) hψ hr

theorem split_edge [NeZero D] (e : c.BoundaryEdge)
    (L : K → B → c.BoundaryEdge → Fin D) (f : B → Fin D) (hl : ∀ k b, L k b e = f b)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    {ψ : Input B R} (hψ : ‖ψ‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    moment (gaussianGraphLaw G D 2) (kernel c L s w U) r ψ ≤
      ∑ i, ENNReal.ofReal (weight f ψ i) *
        moment (gaussianGraphLaw G D 2) (kernel c L s w U) r (slice f ψ i) := by
  obtain ⟨v, t, ht⟩ := at_endpoint (D := D) e
  have hm (k b η) : c.cutAtSite v η (L k b) t = f b := (ht η _).trans (hl k b)
  by_cases hv : v.val ∈ U
  · exact active_edge v t L f hm s w U hv hψ hr
  exact by_output _ (kernel_measurable L s w U) f (outputTag v t)
    (inactive_support v t L f hm s w U hv) hψ hr

/-- Any purification on the open labels is controlled by deterministic product inputs.
The labels in K are untouched and remain part of the squared norm. -/
theorem graph_product [NeZero D] {E : Type*} [Fintype E]
    (L : K → B → c.BoundaryEdge → Fin D) (edge : E → c.BoundaryEdge) (lab : E → B → Fin D)
    (hl : ∀ e k b, L k b (edge e) = lab e b)
    (hinj : ∀ b b', (∀ e, lab e b = lab e b') → b = b')
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) {r : ℝ} (hr : 1 ≤ r) {M : ℝ≥0∞}
    (hM : ∀ b, columnMoment (gaussianGraphLaw G D 2) (kernel c L s w U) r b ≤ M)
    (ψ : Input B R) (hψ : ‖ψ‖ = 1) :
    moment (gaussianGraphLaw G D 2) (kernel c L s w U) r ψ ≤ M := by
  exact moment_le_columns _ _ r M lab hinj
    (fun e _ h ↦ split_edge (edge e) L (lab e) (hl e) s w U h hr) hM ψ hψ

end PEPSProofs.ReadoutBorn.SevenBoundary
