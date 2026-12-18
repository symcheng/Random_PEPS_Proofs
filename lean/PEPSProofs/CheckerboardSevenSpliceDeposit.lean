import PEPSProofs.CheckerboardSevenSpliceWhite

/-! Return the remaining integral in native boundary coordinates, with one new input. -/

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

def deposit [NeZero D] (a : Seam G R S) (H : M → P → Rim G S → Fin D)
    (m : M) (p : Fin D × P) (f : Rim G S) : Fin D :=
  if f.val = a.val then p.1 else if Cross R S f.val then 0 else H m p.2 f

omit [Fintype M] [Fintype P] in
theorem reduced_port [NeZero D] (a : Seam G R S) (H : M → P → Rim G S → Fin D) :
    reduced (others a) (mark a H) = port (deposit a H) := by
  funext m p f
  change overlay (others a) (mark a H) m _ f =
    if f.val = a.val then p.1 else if Cross R S f.val then 0 else port H m p.2 f
  by_cases h : f.val = a.val
  · simp [overlay, mem_others, mark, h]
  by_cases hc : Cross R S f.val <;> simp [overlay, mem_others, mark, h, hc]

theorem deposited_moment [NeZero D] (a : Seam G R S) (H : M → P → Rim G S → Fin D)
    (φ : Input P Q) (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    nextMoment (others a) (mark a H) φ t w U r =
      ∫⁻ y, moment (gaussianGraphLaw G D 2) (kernel (RegionCut G S) (port (deposit a H)) t w U) r
        (attach φ (link y)) ∂law (Leg D) := by
  rw [nextMoment, reduced_port]

theorem measurable_blockCost (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    Measurable (fun ψ : Input B J ↦ blockCost R S L s w U r ψ) := by
  have hm := net_measurable R (feed R S L) s w U
  have he := measurable_moment (μ := gaussianGraphLaw G D 2) (R := J)
    (T := fun x ↦ expose (net R (feed R S L) s w U x))
    (fun o b ↦ hm o.2 (o.1,b)) r
  simp only [blockCost, launch, emission_norm]
  exact he

theorem split_payment {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} {ν : Measure X} {F : Y → X → ℝ≥0∞} {g H : Y → ℝ≥0∞} {C : X → ℝ≥0∞}
    (hg : Measurable g) (hC : Measurable C) (hH : Measurable H)
    (h : ∀ᵐ y ∂μ, ∀ x, F y x ≤ C x * H y) :
    (∫⁻ y, g y * (∫⁻ x, F y x ∂ν) ∂μ) ≤
      (∫⁻ x, C x ∂ν) * ∫⁻ y, g y * H y ∂μ := by
  rw [← lintegral_const_mul _ (show Measurable (fun y ↦ g y * H y) from hg.mul hH)]
  refine lintegral_mono_ae (h.mono fun y hy ↦ ?_)
  rw [mul_left_comm _ (g y), ← lintegral_mul_const _ hC]
  exact mul_le_mul_right (lintegral_mono hy) _

end PEPSProofs.ReadoutBorn.SevenBoundary
