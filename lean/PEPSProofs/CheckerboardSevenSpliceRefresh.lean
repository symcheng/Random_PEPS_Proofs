import PEPSProofs.ReadoutDeletionNearHalfCut
import PEPSProofs.CheckerboardSevenSpliceProduct

/-! Resample the entire sending block and leave all other sites unchanged. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}
  {K M B P J Q : Type*}

/-- Use an independent full draw on R only. The unused sites of either draw
are intentionally retained, so the next cut still has the native graph law. -/
def patchRows (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (R : Finset V)
    (p : gaussianGraphSamples G D 2 × gaussianGraphSamples G D 2) :=
  (readoutCutIso G D R).symm ((readoutCutIso G D R p.1).1, (readoutCutIso G D R p.2).2)

theorem patch_preserving (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (R : Finset V) :
    MeasurePreserving (patchRows G D R)
      ((gaussianGraphLaw G D 2).prod (gaussianGraphLaw G D 2)) (gaussianGraphLaw G D 2) := by
  have he := readoutCutIso_measurePreserving (G := G) D R
  exact (he.symm (readoutCutIso G D R)).comp
    ((measurePreserving_fst.comp he).prod (measurePreserving_snd.comp he))

theorem patch_in (x z : gaussianGraphSamples G D 2) {v : V} (hv : v ∈ R) :
    patchRows G D R (x,z) v = x v := by
  exact readoutCutIso_symm_inside R ((readoutCutIso G D R) x).1
    ((readoutCutIso G D R) z).2 ⟨v,hv⟩

theorem patch_out (x z : gaussianGraphSamples G D 2) {v : V} (hv : v ∉ R) :
    patchRows G D R (x,z) v = z v := by
  exact readoutCutIso_symm_outside R ((readoutCutIso G D R) x).1
    ((readoutCutIso G D R) z).2 ⟨v,hv⟩

theorem net_depends (R : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (x z : gaussianGraphSamples G D 2) (hv : ∀ v ∈ R, x v = z v) :
    net R L s w U x = net R L s w U z := by
  funext o b
  unfold net
  refine congrArg (s * ·) (GaugeGrouping.graphOpenRegionNetwork_congr_site _ _ _ ?_)
  intro v h
  funext i j
  simp only [physicalField, partialAmplitude, weightedRows, gaussianGraphRows, hv v h]

variable [Fintype K] [Fintype B] [Fintype J]

def launch (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J)
    (x : gaussianGraphSamples G D 2) :=
  emission (net R (feed R S L) s w U x) ψ

theorem launch_measurable (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J) :
    Measurable (launch R S L s w U ψ) := by
  exact emission_measurable (net_measurable _ _ _ _ _) ψ

variable [Fintype M] [Fintype P] [Fintype Q]

theorem patch_energy [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (x z : gaussianGraphSamples G D 2) (ψ : Input B J) (φ : Input P Q) :
    energy (net (R ∪ S) (merge L H) (s * t) w U (patchRows G D R (x,z))) (attach φ ψ) =
      energy (net S (feed R S H) t w U z)
        (attach φ (launch R S L s w U ψ x)) := by
  rw [net_union_energy hd, net_depends R _ _ _ _ _ x (fun _ h ↦ patch_in x z h),
    net_depends S (feed R S H) _ _ _ _ z (fun _ h ↦ patch_out x z
      (fun h' ↦ Finset.disjoint_left.mp hd h' h))]
  rfl

theorem net_union_moment [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) (φ : Input P Q) :
    moment (gaussianGraphLaw G D 2) (net (R ∪ S) (merge L H) (s * t) w U) r (attach φ ψ) =
      ∫⁻ x, moment (gaussianGraphLaw G D 2) (net S (feed R S H) t w U) r
        (attach φ (launch R S L s w U ψ x)) ∂gaussianGraphLaw G D 2 := by
  have hp := patch_preserving G D R
  have hm := measurable_inverse (net_measurable (R ∪ S) (merge L H) (s * t) w U) (attach φ ψ) r
  unfold moment
  refine (hp.lintegral_comp hm).symm.trans ?_
  refine (lintegral_prod _ (hm.comp hp.measurable).aemeasurable).trans ?_
  exact lintegral_congr fun x ↦ lintegral_congr fun z ↦
    congrArg (readoutInverseEnergy r) (patch_energy hd L H s t w U x z ψ φ)

theorem kernel_union_moment [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) (φ : Input P Q) :
    moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach φ ψ) =
      ∫⁻ x, moment (gaussianGraphLaw G D 2)
        (kernel (RegionCut G S) (port (feed R S H)) t w U) r
        (attach φ (launch R S L s w U ψ x)) ∂gaussianGraphLaw G D 2 := by
  refine (net_moment _ _ _ _ _ _ _).symm.trans ?_
  refine (net_union_moment hd L H s t w U r ψ φ).trans ?_
  exact lintegral_congr fun _ ↦ net_moment _ _ _ _ _ _ _

end PEPSProofs.ReadoutBorn.SevenBoundary
