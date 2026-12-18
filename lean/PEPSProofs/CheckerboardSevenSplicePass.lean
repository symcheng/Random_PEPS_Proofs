import PEPSProofs.CheckerboardSevenSpliceDeposit

/-! Integrate the inputs consumed now and carry the remaining weighted input to the next region. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V} {v : V}
  {K M B P J Q : Type*} [Fintype K] [Fintype M] [Fintype B] [Fintype P] [Fintype J] [Fintype Q]

attribute [local instance] looseIndices

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Y} {ν : Measure X} {g : Y → ℝ≥0∞} {φ : Y → Input P Q} {ψ : X → Input B J}

theorem pass_unmarked [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ = 1)
    (hψ : Measurable ψ) {r : ℝ} (hr : 1 ≤ r)
    (hH : ∀ m p, plug (R := R) (S := S) (fun _ ↦ 0) (H m p) = H m p) :
    (∫⁻ y, g y * (∫⁻ x, moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach (φ y) (ψ x)) ∂ν) ∂μ) ≤
      (∫⁻ x, blockCost R S L s w U r (ψ x) ∂ν) *
        ∫⁻ y, g y * moment (gaussianGraphLaw G D 2)
          (kernel (RegionCut G S) (port H) t w U) r (φ y) ∂μ := by
  refine split_payment hg ((measurable_blockCost R S L s w U r).comp hψ)
    ((measurable_moment (kernel_measurable (port H) t w U) r).comp hm) ?_
  exact hφ.mono fun y hy x ↦ drop_block hd L H s t w U hr (ψ x) (φ y) hy hH

theorem pass_white [NeZero D] (hd : Disjoint R S) {a : Seam G R S} {u : R}
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hg : Measurable g) (hm : Measurable φ) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ = 1)
    (hψ : Measurable ψ) {r : ℝ} (hr : 1 ≤ r)
    (e : IncidentEdge G u.val) (he : e.val = a.val) (hu : u.val ∈ U)
    (hw : ∀ p, w u.val p = w u.val 0) :
    (∫⁻ y, g y * (∫⁻ x, moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach (φ y) (ψ x)) ∂ν) ∂μ) ≤
      (∫⁻ x, blockCost R S L s w U r (ψ x) ∂ν) *
        ∫⁻ z, g z.1 * moment (gaussianGraphLaw G D 2)
          (kernel (RegionCut G S) (port (deposit a H)) t w U) r
          (attach (φ z.1) (link z.2)) ∂μ.prod (law (Leg D)) := by
  rw [← reduced_port, next_weighted _ _ _ _ _ hm g hg]
  have hnext : Measurable (fun y ↦ nextMoment (others a) (mark a H) (φ y) t w U r) :=
    ((measurable_moment (kernel_measurable (reduced (others a) (mark a H)) t w U) r).comp
      (attach_joint hm)).lintegral_prod_right'
  refine split_payment hg ((measurable_blockCost R S L s w U r).comp hψ) hnext ?_
  exact hφ.mono fun y hy x ↦ white_transfer hd L H s t w U r (ψ x) (φ y) e he hu hw hy hr

end PEPSProofs.ReadoutBorn.SevenBoundary
