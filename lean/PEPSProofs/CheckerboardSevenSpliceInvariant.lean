import PEPSProofs.CheckerboardSevenSplicePhysical
import PEPSProofs.CheckerboardSevenFanStep

/-! Conditional transfer for a rotation-invariant output with independent residual graph. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {X B J : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {D : ℕ}

def Covariant (ν : Measure X) (g : X → Bundle B J D) : Prop :=
  ∀ U : Rotation D, ∃ f : X → X,
    MeasurePreserving f ν ν ∧ ∀ x, spin 1 (g (f x)) = spin U (g x)

variable [Fintype B] [Fintype J]

theorem invariant_bound {O Y : Type*} [Fintype O] [MeasurableSpace Y] {μ : Measure Y}
    [SFinite μ] {A : Y → O → B × Fin D → ℂ} (hA : ∀ o b, Measurable (fun y ↦ A y o b))
    {g : X → Bundle B J D} (hg : Measurable g) (hc : Covariant ν g)
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0∞} (hk : K ≠ 0)
    (hu : ∀ v : Bundle B J D, ‖v‖ = 1 → rotor μ A r v ≤ K) :
    (∫⁻ x, moment μ A r (spin 1 (g x)) ∂ν) ≤
      (∫⁻ x, readoutInverseEnergy r (‖g x‖ ^ 2) ∂ν) * K := by
  unfold Covariant at hc
  choose f hf he using hc
  have h := weighted_transfer (w := fun _ ↦ 1) hA measurable_const hg f hf he
    (fun _ _ ↦ rfl) hr hk hu
  simpa only [one_mul] using h

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : FrontierFive.Cut G} {M P Q : Type*} [Fintype M] [Fintype P] [Fintype Q]

attribute [local instance] looseIndices

theorem invariant_front [NeZero D] (S : Finset c.BoundaryEdge)
    (F : M → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    {g : X → Bundle (Loose S D) J D} (hg : Measurable g) (hc : Covariant ν g) :
    (∫⁻ x, moment (gaussianGraphLaw G D 2) (frontier S F φ t w U) r (spin 1 (g x)) ∂ν) ≤
      (∫⁻ x, readoutInverseEnergy r (‖g x‖ ^ 2) ∂ν) * nextMoment S F φ t w U r := by
  rw [← next_eq]
  have hm := frontier_measurable S F φ t w U
  refine invariant_bound hm hg hc hr (delivered_ne hm _ hr) ?_
  let lab (i : {e : c.BoundaryEdge // e ∈ S}) (b : Loose S D) := b i
  exact rotor_bound hm lab (fun _ _ h ↦ funext h) hr
    (frontier_split S F φ t w U hφ hr)
    (fun b ↦ (frontier_same S F φ t w U b (fun _ ↦ 0) r).le)

end PEPSProofs.ReadoutBorn.SevenBoundary
