import PEPSProofs.CheckerboardSevenSpliceRegion

/-! The TNLean open tensor at a single vertex has no internal edge to sum over. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

def atPoint (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Rim G {v} ≃ IncidentEdge G v :=
  (seedCut (G := G) {v}).oneHoleBoundaryEquiv v rfl

omit [Fintype V] in
theorem no_loop (v : V) : IsEmpty (Core G {v}) := by
  refine ⟨fun e ↦ e.val.property.1.ne ?_⟩
  exact (Finset.mem_singleton.mp e.property.1).trans (Finset.mem_singleton.mp e.property.2).symm

def pointRows (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) :
    Output G D {v} ≃ Fin 2 ⊕ SiteIndex G D v :=
  Equiv.piUnique (fun u : ↥({v} : Finset V) ↦ Fin 2 ⊕ SiteIndex G D u.val)

abbrev pointIndex (v : V) (θ : Rim G {v} → Fin D) : SiteIndex G D v :=
  θ ∘ (atPoint G v).symm

omit [Fintype V] in
theorem point_inj (v : V) : Function.Injective (pointIndex (G := G) (D := D) v) := by
  intro θ η h
  exact (atPoint G v).symm.surjective.injective_comp_right h

omit [Fintype V] in
theorem point_config (v : V) (θ : Rim G {v} → Fin D) (k : Core G {v} → Fin D) :
    (fun e : IncidentEdge G v ↦ (graphRegionIncidentConfigEquiv {v}).symm (k,θ)
      ⟨e.val, isRegionIncidentEdge_of_regionVertex {v} ⟨v,by simp⟩ e⟩) = pointIndex v θ := by
  funext e
  exact congrFun (congrArg Prod.snd ((graphRegionIncidentConfigEquiv {v}).apply_symm_apply (k,θ)))
    ((atPoint G v).symm e)

theorem point_field (v : V) (θ : Rim G {v} → Fin D) (σ : Output G D {v})
    (A : SiteRows G D 2) (U : Finset V) :
    graphOpenRegionNetwork (physicalField A U) {v} θ σ =
      physicalField A U v (pointIndex v θ) (pointRows G D v σ) := by
  let := no_loop (G := G) v
  rw [graphOpenRegionNetwork_eq_sum_internal, Fintype.sum_unique, Fintype.prod_unique]
  exact congrArg (fun i ↦ physicalField A U v i (pointRows G D v σ)) (point_config v θ _)

omit [Fintype K] [Fintype B] in
theorem net_point (L : K → B → Rim G {v} → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2)
    (k : K) (o : Fin 2 ⊕ SiteIndex G D v) (b : B) :
    net {v} L s w U z (k,(pointRows G D v).symm o) b =
      s * physicalField (weightedRows (gaussianGraphRows z) w) U v (pointIndex v (L k b)) o := by
  rw [net, point_field, Equiv.apply_symm_apply]

end PEPSProofs.ReadoutBorn.SevenBoundary
