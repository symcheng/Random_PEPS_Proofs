import PEPSProofs.FrontierEndpointGaussian
import PEPSProofs.CheckerboardSevenGiftMoments
import PEPSProofs.ReadoutSeedGraphSplit

/-! Select any finite list of distinct coordinates at a graph site, with optional conjugation. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate

variable {I N : Type*} [Fintype I] [Fintype N]

def subDraw (e : I ↪ N) (x : Sample N) : Sample I :=
  WithLp.toLp 2 fun t ↦ x (e t.1,t.2)

theorem subDraw_coord (e : I ↪ N) (x : Sample N) (i : I) :
    coordinate i (subDraw e x) = coordinate (e i) x := by
  simp only [coordinate_apply, subDraw]

theorem subDraw_preserving (e : I ↪ N) :
    MeasurePreserving (subDraw e) (law N) (law I) := by
  classical
  let f (x : Sample (Fin 1 × N)) : Sample (Fin 1 × I) :=
    WithLp.toLp 2 fun t ↦ x ((t.1.1,e t.1.2),t.2)
  have hf : MeasurePreserving f (law (Fin 1 × N)) (law (Fin 1 × I)) :=
    restrictGaussian_measurePreserving 1 e
  exact (reindexSample_measurePreserving (Equiv.uniqueProd I (Fin 1))).comp
    (hf.comp (reindexSample_measurePreserving (Equiv.uniqueProd N (Fin 1)).symm))

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

def hole (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (seedCut (G := G) ∅).Remaining := ⟨v,Finset.notMem_empty v⟩

def mirror (v : V) (x : gaussianGraphSiteSample G D 2 v) : gaussianGraphSiteSample G D 2 v :=
  reindexSample ((seedCut (G := G) ∅).endpointSampleIndex (D := D) (p := 2) (hole G v)).symm
    ((seedCut (G := G) ∅).endpointSampleIsometry (hole G v) x)

theorem mirror_preserving (v : V) :
    MeasurePreserving (mirror (G := G) (D := D) v)
      (gaussianGraphSiteLaw G D 2 v) (gaussianGraphSiteLaw G D 2 v) := by
  exact (reindexSample_measurePreserving
    ((seedCut (G := G) ∅).endpointSampleIndex (D := D) (p := 2) (hole G v)).symm).comp
      ((seedCut (G := G) ∅).endpointSample_measurePreserving (hole G v))

theorem mirror_coord (v : V) (x : gaussianGraphSiteSample G D 2 v)
    (i : Fin 2 × Fin (Fintype.card (SiteIndex G D v))) :
    coordinate i (mirror v x) = star (coordinate i x) := by
  unfold mirror hole
  rw [coordinate_reindexSample, Equiv.symm_symm,
    FrontierFive.Cut.endpointSample_coordinate, Equiv.symm_apply_apply]
  rfl

abbrev Slots (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) :=
  Fin 2 × Fin (Fintype.card (SiteIndex G D v))

def siteDraw (v : V) (e : I ↪ Slots G D v) (z : gaussianGraphSamples G D 2) : Sample I :=
  subDraw e (mirror v (z v))

theorem siteDraw_preserving (v : V) (e : I ↪ Slots G D v) :
    MeasurePreserving (siteDraw v e) (gaussianGraphLaw G D 2) (law I) := by
  exact (subDraw_preserving e).comp ((mirror_preserving v).comp
    (measurePreserving_eval (gaussianGraphSiteLaw G D 2) v))

theorem siteDraw_coord (v : V) (e : I ↪ Slots G D v)
    (z : gaussianGraphSamples G D 2) (i : I) :
    star (coordinate i (siteDraw v e z)) = coordinate (e i) (z v) := by
  rw [siteDraw, subDraw_coord, mirror_coord, star_star]

end PEPSProofs.ReadoutBorn.SevenBoundary
