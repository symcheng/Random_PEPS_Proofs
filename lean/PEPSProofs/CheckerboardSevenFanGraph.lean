import PEPSProofs.CheckerboardSevenFanTransport
import PEPSProofs.CheckerboardSevenFanSender

/-! Remove the loose edges of an actual remaining graph and price one marked sender. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {K P Q J H : Type*}
  [Fintype K] [Fintype P] [Fintype Q] [Fintype J] [Fintype H] {n : ℕ}

attribute [local instance] looseIndices

/-- All hypotheses about the recipient are discharged by the graph calculation.
F specifies the other boundary data and may put any number of pending bonds at one site. -/
theorem graph_send [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    (W : Sender D n H) (e : Loose S D × J ≃ H) :
    (∫⁻ x, W.weight (dataGram x) * moment (gaussianGraphLaw G D 2)
      (frontier S F φ s w U) r (spin 1 (sending W e x)) ∂law (Fin n × Leg D)) ≤
      cost W r * delivered (gaussianGraphLaw G D 2) (frontier S F φ s w U) r (fun _ ↦ 0) := by
  let lab (i : {e : c.BoundaryEdge // e ∈ S}) (b : Loose S D) := b i
  have hm := frontier_measurable S F φ s w U
  refine sender_split W e hm lab (fun _ _ h ↦ funext h) hr (delivered_ne hm _ hr) ?_ ?_
  · exact frontier_split S F φ s w U hφ hr
  intro b
  exact (frontier_same S F φ s w U b (fun _ ↦ 0) r).le

/-- The sender and the pending registers enter the original graph in a single contraction. -/
theorem attached_send [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    (W : Sender D n H) (e : Loose S D × J ≃ H) :
    (∫⁻ x, W.weight (dataGram x) * moment (gaussianGraphLaw G D 2)
      (kernel c (overlay S F) s w U) r (attach φ (spin 1 (sending W e x)))
      ∂law (Fin n × Leg D)) ≤
      cost W r * delivered (gaussianGraphLaw G D 2) (frontier S F φ s w U) r (fun _ ↦ 0) := by
  have h := graph_send S F φ s w U hφ hr W e
  simpa only [frontier, hold_moment] using h

end PEPSProofs.ReadoutBorn.SevenBoundary
