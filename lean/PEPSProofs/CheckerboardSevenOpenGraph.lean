import QICLean.Probability.HaarProjection
import PEPSProofs.CheckerboardSevenOpenMoment
import PEPSProofs.FrontierAugmentedCut
import PEPSProofs.ReadoutDeletionNearHalfSupport

/-! Actual PEPS cut amplitudes with fixed closed and variable open indices. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {B K R : Type*}

/-- The first factor of the output keeps the closed indices, with no projection. -/
def kernel (c : FrontierFive.Cut G) (L : K → B → c.BoundaryEdge → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2)
    (o : K × c.CutRows D 2) (b : B) : ℂ :=
  s * c.cutAmplitude (weightedRows (gaussianGraphRows z) w) U o.2 (L o.1 b)

theorem kernel_measurable (L : K → B → c.BoundaryEdge → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (o : K × c.CutRows D 2) (b : B) :
    Measurable (fun z ↦ kernel c L s w U z o b) := by
  simp only [kernel, cutAmplitude, Matrix.of_apply]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun η _ ↦
    Finset.measurable_fun_prod _ fun v _ ↦ ?_)
  by_cases hv : v.val ∈ U
  · cases ho : o.2 v <;> simp only [partialAmplitude, hv, ite_true, weightedRows] <;> fun_prop
  simp only [partialAmplitude, hv, ite_false]
  exact measurable_const

omit [Fintype V] in
theorem at_endpoint (e : c.BoundaryEdge) :
    ∃ v : c.Remaining, ∃ t : IncidentEdge G v.val,
      ∀ (η : c.InternalEdge → Fin D) (b : c.BoundaryEdge → Fin D), c.cutAtSite v η b t = b e := by
  refine ⟨c.exposedEndpoint e, ⟨e.val, c.exposedEndpoint_incident e⟩, ?_⟩
  intro η b
  exact congrFun (congrArg Prod.snd
    (c.localIndexEquiv_cutAtSite (c.exposedEndpoint e) η b)) ⟨e, rfl⟩

def outputTag [NeZero D] (v : c.Remaining) (t : IncidentEdge G v.val)
    (o : K × c.CutRows D 2) : Fin D :=
  (o.2 v).elim (fun _ ↦ 0) (fun a ↦ a t)

theorem inactive_support [NeZero D] (v : c.Remaining) (t : IncidentEdge G v.val)
    (L : K → B → c.BoundaryEdge → Fin D) (f : B → Fin D)
    (hl : ∀ k b η, c.cutAtSite v η (L k b) t = f b)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v.val ∉ U)
    (z : gaussianGraphSamples G D 2) (o : K × c.CutRows D 2) (b : B)
    (hne : f b ≠ outputTag v t o) : kernel c L s w U z o b = 0 := by
  simp only [kernel, cutAmplitude, Matrix.of_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η _ ↦
    Finset.prod_eq_zero (Finset.mem_univ v) ?_)
  simp only [partialAmplitude, hv, ite_false]
  unfold outputTag at hne
  cases h : o.2 v with
  | inl => rfl
  | inr a =>
    have ha : c.cutAtSite v η (L o.1 b) ≠ a := by
      intro he
      apply hne
      rw [h, ← hl o.1 b η, he]
      rfl
    exact ite_eq_right ha

end PEPSProofs.ReadoutBorn.SevenBoundary
