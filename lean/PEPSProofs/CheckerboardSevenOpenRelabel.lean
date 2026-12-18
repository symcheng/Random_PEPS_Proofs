import PEPSProofs.CheckerboardSevenOpenRatio
import PEPSProofs.ReadoutClosedRows

/-! Virtual label permutations preserve the joint Gaussian graph law. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G}

def relabelIndex (c : FrontierFive.Cut G) (π : c.BoundaryEdge → Equiv.Perm (Fin D))
    (v : V) : Equiv.Perm (SiteIndex G D v) := by
  classical
  exact Equiv.piCongrRight fun e : IncidentEdge G v ↦
    if h : c.IsBoundary e.val then π ⟨e.val, h⟩ else Equiv.refl _

omit [Fintype V] in
theorem relabel_at (π : c.BoundaryEdge → Equiv.Perm (Fin D)) (v : c.Remaining)
    (η : c.InternalEdge → Fin D) (a : c.BoundaryEdge → Fin D) :
    relabelIndex c π v.val (c.cutAtSite v η a) = c.cutAtSite v η (fun e ↦ π e (a e)) := by
  funext t
  by_cases ht : c.IsInternal t.val
  · have hn : ¬ c.IsBoundary t.val := fun h ↦
      h.elim (fun hl ↦ ht.1 hl.1) (fun hr ↦ ht.2 hr.2)
    simp only [relabelIndex, Equiv.piCongrRight_apply, Pi.map, cutAtSite, dite_eq_right hn,
      dite_eq_left ht, Equiv.refl_apply]
  simp only [relabelIndex, Equiv.piCongrRight_apply, Pi.map, cutAtSite, dite_eq_right ht,
    dite_eq_left (c.boundary_of_not_internal v t ht)]

def relabelEntry (π : c.BoundaryEdge → Equiv.Perm (Fin D)) (v : V) : Equiv.Perm (Index G D v) :=
  let e := Fintype.equivFin (SiteIndex G D v)
  (Equiv.refl _).prodCongr ((e.symm.trans (relabelIndex c π v)).trans e)

def relabel (π : c.BoundaryEdge → Equiv.Perm (Fin D)) (z : gaussianGraphSamples G D 2) :
    gaussianGraphSamples G D 2 :=
  fun v ↦ reindexSample (relabelEntry π v).symm (z v)

theorem relabel_law (π : c.BoundaryEdge → Equiv.Perm (Fin D)) :
    MeasurePreserving (relabel π) (gaussianGraphLaw G D 2) (gaussianGraphLaw G D 2) := by
  exact measurePreserving_pi (gaussianGraphSiteLaw G D 2) (gaussianGraphSiteLaw G D 2)
    (f := fun v ↦ reindexSample (relabelEntry π v).symm)
    fun v ↦ reindexSample_measurePreserving _

theorem relabel_row (π : c.BoundaryEdge → Equiv.Perm (Fin D)) (z : gaussianGraphSamples G D 2)
    (v : V) (p : Fin 2) (i : SiteIndex G D v) :
    gaussianGraphRows (relabel π z) v p i = gaussianGraphRows z v p (relabelIndex c π v i) := by
  simp [gaussianGraphRows, relabel, coordinate_reindexSample, relabelEntry]

theorem relabel_local (π : c.BoundaryEdge → Equiv.Perm (Fin D)) (z : gaussianGraphSamples G D 2)
    (w : V → Fin 2 → ℝ) (U : Finset V) (v : V)
    (a : Fin 2 ⊕ SiteIndex G D v) (i : SiteIndex G D v) :
    partialAmplitude (weightedRows (gaussianGraphRows (relabel π z)) w) U v a i =
      partialAmplitude (weightedRows (gaussianGraphRows z) w) U v
        ((Equiv.sumCongr (Equiv.refl _) (relabelIndex c π v)) a) (relabelIndex c π v i) := by
  cases a <;> simp [partialAmplitude, weightedRows, relabel_row]

def relabelOutput (π : c.BoundaryEdge → Equiv.Perm (Fin D)) : Equiv.Perm (c.CutRows D 2) :=
  Equiv.piCongrRight fun v : c.Remaining ↦
    Equiv.sumCongr (Equiv.refl _) (relabelIndex c π v.val)

theorem relabel_amplitude (π : c.BoundaryEdge → Equiv.Perm (Fin D))
    (z : gaussianGraphSamples G D 2) (w : V → Fin 2 → ℝ) (U : Finset V)
    (o : c.CutRows D 2) (a : c.BoundaryEdge → Fin D) :
    c.cutAmplitude (weightedRows (gaussianGraphRows (relabel π z)) w) U o a =
      c.cutAmplitude (weightedRows (gaussianGraphRows z) w) U (relabelOutput π o)
        (fun e ↦ π e (a e)) := by
  simp only [cutAmplitude, Matrix.of_apply]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [relabel_local, relabel_at]
  rfl

end PEPSProofs.ReadoutBorn.SevenBoundary
