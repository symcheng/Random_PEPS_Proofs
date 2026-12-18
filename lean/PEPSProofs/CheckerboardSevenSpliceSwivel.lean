import PEPSProofs.CheckerboardSevenSpliceTransfer

/-! Rotate a physical row and one incident edge together under the graph Gaussian law. -/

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

abbrev Side (e : IncidentEdge G v) (D : ℕ) := {f : IncidentEdge G v // f ≠ e} → Fin D

def slots (e : IncidentEdge G v) (D : ℕ) :
    Fin 2 × Fin (Fintype.card (SiteIndex G D v)) ≃ Fin (Fintype.card (Side e D)) × Leg D :=
  ((Equiv.refl (Fin 2)).prodCongr ((Fintype.equivFin _).symm.trans
    (Equiv.funSplitAt e (Fin D)))).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodComm _ _).trans ((Fintype.equivFin _).prodCongr (Equiv.refl _))))

theorem slots_apply (e : IncidentEdge G v) (i : SiteIndex G D v) (p : Fin 2) :
    slots e D (p,Fintype.equivFin _ i) =
      (Fintype.equivFin (Side e D) (fun f ↦ i f.val),p,i e) := by
  simp only [slots, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply]
  rfl

def swivel (e : IncidentEdge G v) (A : Rotation D) (x : gaussianGraphSiteSample G D 2 v) :=
  reindexSample (slots e D).symm
    (gaussianRotateRows _ A (reindexSample (slots e D) x))

theorem swivel_preserving (e : IncidentEdge G v) (A : Rotation D) :
    MeasurePreserving (swivel e A) (gaussianGraphSiteLaw G D 2 v) (gaussianGraphSiteLaw G D 2 v) := by
  exact (reindexSample_measurePreserving (slots e D).symm).comp
    ((gaussianRotateRows_measurePreserving _ A).comp (reindexSample_measurePreserving _))

theorem swivel_apply (e : IncidentEdge G v) (A : Rotation D) (x : gaussianGraphSiteSample G D 2 v)
    (i : Fin D → SiteIndex G D v) (he : ∀ d, i d e = d)
    (hf : ∀ f ≠ e, ∀ d d', i d f = i d' f) (l : Leg D) :
    coordinate (l.1,Fintype.equivFin _ (i l.2)) (swivel e A x) =
      ∑ j : Leg D, A.valᴴ l j * coordinate (j.1,Fintype.equivFin _ (i j.2)) x := by
  rw [swivel, coordinate_reindexSample, Equiv.symm_symm, slots_apply, he, coordinate_gaussianRotateRows]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (_ * ·) ?_
  rw [coordinate_reindexSample]
  refine congrArg (fun t ↦ coordinate t x) ((slots e D).symm_apply_eq.mpr ?_)
  rw [slots_apply, he]
  exact Prod.ext (congrArg (Fintype.equivFin (Side e D)) (funext fun f ↦ hf f.val f.property _ _)) rfl

def turnSite (e : IncidentEdge G v) (A : Rotation D) (z : gaussianGraphSamples G D 2) :=
  (gaussianGraphSplit G D 2 v).symm ((gaussianGraphSplit G D 2 v z).1, swivel e A (z v))

theorem turnSite_preserving (e : IncidentEdge G v) (A : Rotation D) :
    MeasurePreserving (turnSite e A) (gaussianGraphLaw G D 2) (gaussianGraphLaw G D 2) := by
  have h := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 2) v
  exact (h.symm (gaussianGraphSplit G D 2 v)).comp
    (((MeasurePreserving.id _).prod (swivel_preserving e A)).comp h)

theorem turnSite_off (e : IncidentEdge G v) (A : Rotation D) (z : gaussianGraphSamples G D 2)
    {u : V} (hu : u ≠ v) : turnSite e A z u = z u := by
  exact splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v
    ((gaussianGraphSplit G D 2 v z).1,swivel e A (z v)) ⟨u,hu⟩

theorem turnSite_on (e : IncidentEdge G v) (A : Rotation D) (z : gaussianGraphSamples G D 2) :
    turnSite e A z v = swivel e A (z v) := by
  exact splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D 2) v
    ((gaussianGraphSplit G D 2 v z).1,swivel e A (z v))

theorem physical_swivel (e : IncidentEdge G v) (A : Rotation D) (z : gaussianGraphSamples G D 2)
    (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v ∈ U) (hw : ∀ p, w v p = w v 0)
    (i : Fin D → SiteIndex G D v) (he : ∀ d, i d e = d)
    (hf : ∀ f ≠ e, ∀ d d', i d f = i d' f) (l : Leg D) :
    physicalField (weightedRows (gaussianGraphRows (turnSite e A z)) w) U v (i l.2) (.inl l.1) =
      ∑ j : Leg D, A.valᴴ l j *
        physicalField (weightedRows (gaussianGraphRows z) w) U v (i j.2) (.inl j.1) := by
  simp only [physicalField, partialAmplitude, hv, ite_true, weightedRows, gaussianGraphRows,
    turnSite_on, swivel_apply e A _ i he hf l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hw l.1, hw j.1]
  ring

end PEPSProofs.ReadoutBorn.SevenBoundary
