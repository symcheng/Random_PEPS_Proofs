import PEPSProofs.CheckerboardSevenSpliceSwivel

/-! Varying the distinguished bond changes just one incident slot in the sending region. -/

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

attribute [local instance] looseIndices

variable {a : Seam G R S} {u : R}

theorem unsort_on (hd : Disjoint R S) (b : Loose (others a) D) (d : Fin D) :
    (sortBonds hd a D).symm (b,d) a = d := by
  exact congrArg Prod.snd ((sortBonds hd a D).apply_symm_apply (b,d))

theorem unsort_off (hd : Disjoint R S) (b : Loose (others a) D)
    (f : Seam G R S) (hf : f ≠ a) (d d' : Fin D) :
    (sortBonds hd a D).symm (b,d) f = (sortBonds hd a D).symm (b,d') f := by
  have h (k : Fin D) : (sortBonds hd a D).symm (b,k) f = b (otherBonds hd a ⟨f,hf⟩) := by
    exact congrFun (congrArg Prod.fst ((sortBonds hd a D).apply_symm_apply (b,k)))
      (otherBonds hd a ⟨f,hf⟩)
  exact (h d).trans (h d').symm

def wire (hd : Disjoint R S) (b : Loose (others a) D) (η : Core G R → Fin D)
    (θ : Rim G R → Fin D) (u : R) (d : Fin D) : SiteIndex G D u.val :=
  fun e ↦ (graphRegionIncidentConfigEquiv R).symm
    (η,plug ((sortBonds hd a D).symm (b,d)) θ)
    ⟨e.val, isRegionIncidentEdge_of_regionVertex R u e⟩

theorem wire_on (hd : Disjoint R S) (b : Loose (others a) D) (η : Core G R → Fin D)
    (θ : Rim G R → Fin D) (e : IncidentEdge G u.val) (he : e.val = a.val)
    (d : Fin D) : wire hd b η θ u d e = d := by
  have hc : Cross R S e.val := he.symm ▸ a.property
  have hb : IsRegionBoundaryEdge R e.val := by
    have ht := isRegionIncidentEdge_of_regionVertex R u e
    simp only [IsRegionBoundaryEdge, IsRegionIncidentEdge, Cross] at ht hc ⊢
    tauto
  have hh := (graphRegionIncidentConfigEquiv R).apply_symm_apply
    (η,plug ((sortBonds hd a D).symm (b,d)) θ)
  refine (congrFun (congrArg Prod.snd hh) ⟨e.val,hb⟩).trans ?_
  change plug _ _ _ = _
  rw [plug, dite_eq_left hc, show (⟨e.val,hc⟩ : Seam G R S) = a from Subtype.ext he]
  exact unsort_on hd b d

theorem wire_off (hd : Disjoint R S) (b : Loose (others a) D) (η : Core G R → Fin D)
    (θ : Rim G R → Fin D) (f : IncidentEdge G u.val) (hf : f.val ≠ a.val)
    (d d' : Fin D) : wire hd b η θ u d f = wire hd b η θ u d' f := by
  have hh (k : Fin D) := (graphRegionIncidentConfigEquiv R).apply_symm_apply
    (η,plug ((sortBonds hd a D).symm (b,k)) θ)
  by_cases hi : f.val.val.1 ∈ R ∧ f.val.val.2 ∈ R
  · exact (congrFun (congrArg Prod.fst (hh d)) ⟨f.val,hi⟩).trans
      (congrFun (congrArg Prod.fst (hh d')) ⟨f.val,hi⟩).symm
  have hb : IsRegionBoundaryEdge R f.val := by
    have ht := isRegionIncidentEdge_of_regionVertex R u f
    simp only [IsRegionBoundaryEdge, IsRegionIncidentEdge] at ht ⊢
    tauto
  refine (congrFun (congrArg Prod.snd (hh d)) ⟨f.val,hb⟩).trans
    (Eq.trans ?_ (congrFun (congrArg Prod.snd (hh d')) ⟨f.val,hb⟩).symm)
  simp only [plug]
  split
  · exact unsort_off hd b _ (fun h ↦ hf (congrArg Subtype.val h)) d d'
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem seam_unique {m : Edge G} (hm : ¬ (m.val.1 ∈ R ∧ m.val.2 ∈ R))
    (e : IncidentEdge G u.val) (he : e.val = m)
    {y : R} (hy : y ≠ u) (f : IncidentEdge G y.val) : f.val ≠ m := by
  intro hf
  have h₁ : m.val.1 = u.val ∨ m.val.2 = u.val := he ▸ e.property
  have h₂ : m.val.1 = y.val ∨ m.val.2 = y.val := hf ▸ f.property
  have h₃ : ¬ (m.val.1 ∈ R ∧ m.val.2 ∈ R) := hm
  rcases h₁ with h | h <;> rcases h₂ with g | g
  · exact hy (Subtype.ext (g.symm.trans h))
  · exact h₃ ⟨h.symm ▸ u.property, g.symm ▸ y.property⟩
  · exact h₃ ⟨g.symm ▸ y.property, h.symm ▸ u.property⟩
  · exact hy (Subtype.ext (g.symm.trans h))

theorem wire_away (hd : Disjoint R S) (b : Loose (others a) D) (η : Core G R → Fin D)
    (θ : Rim G R → Fin D) (e : IncidentEdge G u.val) (he : e.val = a.val)
    {y : R} (hy : y ≠ u) (d d' : Fin D) : wire hd b η θ y d = wire hd b η θ y d' := by
  exact funext fun f ↦ wire_off hd b η θ f (seam_unique (m := a.val) a.property.2.1 e he hy f) d d'

end PEPSProofs.ReadoutBorn.SevenBoundary
