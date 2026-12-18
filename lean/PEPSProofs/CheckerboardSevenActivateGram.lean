import PEPSProofs.CheckerboardSevenActivateMean

/-! Activating one remaining vertex preserves the conditional mean of every cut Gram entry. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS
open PEPSProofs.FrontierFive.Cut
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {K B : Type*} [Fintype K]

def atSplit (h : V → Option (Fin 2)) {v : V} (y : gaussianGraphOutsideSamples G D 2 v)
    (x : gaussianGraphSiteSample G D 2 v) :=
  weightedRows (gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (y,x))) (effectWeight 0 h)

theorem away_insert (v u : c.Remaining) (hne : u ≠ v)
    (h : V → Option (Fin 2)) (U : Finset V) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (x z : gaussianGraphSiteSample G D 2 v.val) :
    activityOperators (atSplit h y x) (insert v.val U) u.val =
      activityOperators (atSplit h y z) U u.val := by
  have hn : u.val ≠ v.val := fun e ↦ hne (Subtype.ext e)
  have he := (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2)
    v.val (y, x) ⟨u.val, hn⟩).trans
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2)
      v.val (y, z) ⟨u.val, hn⟩).symm
  simp only [activityOperators,Finset.mem_insert, hn, false_or]
  split
  · ext i j
    simp only [activeGram, atSplit, weightedRows, gaussianGraphRows, gaussianGraphSplit, he]
  · rfl

theorem product_insert_mean (v : c.Remaining) (h : V → Option (Fin 2))
    {U : Finset V} (hv : v.val ∉ U) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (z : gaussianGraphSiteSample G D 2 v.val)
    (i j : ∀ u : c.Remaining, SiteIndex G D u.val) :
    HasMean (gaussianGraphSiteLaw G D 2 v.val)
      (fun x ↦ ∏ u : c.Remaining,
        activityOperators (atSplit h y x) (insert v.val U) u.val (i u) (j u))
      (∏ u : c.Remaining, activityOperators (atSplit h y z) U u.val (i u) (j u)) := by
  let t := ∏ u ∈ Finset.univ.erase v, activityOperators (atSplit h y z) U u.val (i u) (j u)
  have he (x : gaussianGraphSiteSample G D 2 v.val) :
      (∏ u : c.Remaining, activityOperators (atSplit h y x) (insert v.val U) u.val (i u) (j u)) =
        activeGram (atSplit h y x) v.val (i v) (j v) * t := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl ?_)
    · simp only [activityOperators, Finset.mem_insert_self, ite_true]
    · intro u hu
      rw [away_insert v u (Finset.mem_erase.mp hu).1 h U y x z]
  simp_rw [he]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  have hr : HasMean (gaussianGraphSiteLaw G D 2 v.val)
      (fun x ↦ activeGram (atSplit h y x) v.val (i v) (j v))
      ((1 : Matrix (SiteIndex G D v.val) (SiteIndex G D v.val) ℂ) (i v) (j v)) :=
    root_mean h (i v) (j v) y
  refine ⟨hr.1.mul_const t, ?_⟩
  rw [integral_mul_const, hr.2]
  simp only [activityOperators, hv, ite_false, t]

theorem gram_insert_mean (v : c.Remaining) (h : V → Option (Fin 2))
    {U : Finset V} (hv : v.val ∉ U) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (z : gaussianGraphSiteSample G D 2 v.val)
    (b b' : c.BoundaryEdge → Fin D) :
    HasMean (gaussianGraphSiteLaw G D 2 v.val)
      (fun x ↦ c.cutGram (atSplit h y x) (insert v.val U) b b')
      (c.cutGram (atSplit h y z) U b b') := by
  simp only [cutGram_apply]
  refine sum_mean fun ket ↦ sum_mean fun bra ↦ ?_
  exact product_insert_mean v h hv y z (fun u ↦ c.cutAtSite u ket b')
    (fun u ↦ c.cutAtSite u bra b)

end PEPSProofs.ReadoutBorn.SevenBoundary
