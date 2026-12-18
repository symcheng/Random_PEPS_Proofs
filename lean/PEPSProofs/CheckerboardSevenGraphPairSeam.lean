import PEPSProofs.CheckerboardSevenGraphPairSamples

/-! The two endpoints share exactly one label. Distinct incoming and closed data remain distinguishable. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {x y : V} {R S T : Finset V}
  {B J K M : Type*} [Fintype B] [Fintype J] [Fintype K] [Fintype M]

theorem adjacent_count (ha : G.Adj y x) : (bonds G {y} {x}).card = 1 := by
  rw [point_degree]
  rw [supportDegree, Finset.filter_eq_self.mpr (by simpa using ha), Finset.card_singleton]

def internalBond (D : ℕ) (hd : Disjoint ({y} : Finset V) {x}) (ha : G.Adj y x) :
    Fin D ≃ SeamLabels G {y} {x} D :=
  (Fintype.equivFinOfCardEq (show Fintype.card (SeamLabels G {y} {x} D) = D by
    have he : Fintype.card (Seam G {y} {x}) = 1 := by
      rw [Fintype.card_congr (seamList G hd), Fintype.card_coe, adjacent_count ha.symm]
    change Fintype.card (Seam G {y} {x} → Fin D) = D
    rw [Fintype.card_fun, Fintype.card_fin, he, pow_one])).symm

def addBond (e : Fin D ≃ SeamLabels G R S D) (L : K → B → Rim G T → Fin D)
    (k : K) (p : Fin D × B) := plug (e p.1) (L k p.2)

omit [Fintype V] [Fintype K] [Fintype B] in
theorem addBond_distinct [NeZero D] (e : Fin D ≃ SeamLabels G R S D)
    (ht : ∀ a : Seam G R S, IsRegionBoundaryEdge T a.val)
    {L : K → B → Rim G T → Fin D} (hl : Distinct L)
    (hz : ∀ k b (f : Rim G T), Cross R S f.val → L k b f = 0) :
    Distinct (addBond e L) := by
  rintro ⟨k,d,b⟩ ⟨m,c,p⟩ h
  change plug (e d) (L k b) = plug (e c) (L m p) at h
  have he : d = c := by
    apply e.injective
    funext a
    have hh := congrFun h ⟨a.val,ht a⟩
    exact (dite_eq_left a.property).symm.trans (hh.trans (dite_eq_left a.property))
  have hp : (k,b) = (m,p) := by
    apply hl
    change L k b = L m p
    funext f
    by_cases hf : Cross R S f.val
    · rw [hz _ _ _ hf, hz _ _ _ hf]
    simpa only [plug, dite_eq_right hf] using congrFun h f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rw [he]

theorem pair_on_graph (hd : Disjoint ({y} : Finset V) {x}) (ha : G.Adj y x)
    (L : K → Unit → Rim G {y} → Fin 7) (H : M → B → Rim G {x} → Fin 7)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z p : gaussianGraphSamples G 7 2) (ψ : Input B J) :
    energy (net ({y} ∪ {x}) (merge L H) (s * t) w U
      (patchRows G 7 {y} (z,p))) (attach ψ vacuum) =
      pairEnergy (net {y} (addBond (internalBond 7 hd ha) L) s w U z)
        (net {x} (addBond (internalBond 7 hd ha) H) t w U p) ψ := by
  rw [patch_energy hd]
  exact pair_reindex (internalBond 7 hd ha)
    (net {y} (feed {y} {x} L) s w U z) (net {x} (feed {y} {x} H) t w U p) ψ

theorem graph_pair_moment (hd : Disjoint ({y} : Finset V) {x}) (ha : G.Adj y x)
    {L : K → Unit → Rim G {y} → Fin 7} {H : M → B → Rim G {x} → Fin 7}
    (hL : Distinct L) (hH : Distinct H)
    (hz : ∀ k b (f : Rim G {y}), Cross {y} {x} f.val → L k b f = 0)
    (ho : ∀ m b (f : Rim G {x}), Cross {y} {x} f.val → H m b f = 0)
    {i j : ℕ} (hc : Fintype.card K = 7 ^ j) (hm : Fintype.card M = 7 ^ i)
    (h : V → Option (Fin 2)) (U : Finset V) (hy : y ∈ U) (hx : x ∈ U)
    (r : ℝ) (ψ : Input B J) :
    moment (gaussianGraphLaw G 7 2)
      (net ({y} ∪ {x}) (merge L H) (scaleAt 7 (j + 1) * scaleAt 7 i) (effectWeight 0 h) U)
      r (attach ψ vacuum) = arrayMoment (rowCount (h x) * 7 ^ i) (rowCount (h y) * 7 ^ j) r ψ := by
  let e := internalBond 7 hd ha
  have h₁ := addBond_distinct e (fun a ↦ (regionJoiningEdge_boundary _ _ hd a).1) hL hz
  have h₂ := addBond_distinct e (fun a ↦ (regionJoiningEdge_boundary _ _ hd a).2) hH ho
  have hp := patch_preserving G 7 {y}
  have ht := measurable_inverse (net_measurable ({y} ∪ {x}) (merge L H)
    (scaleAt 7 (j + 1) * scaleAt 7 i) (effectWeight 0 h) U) (attach ψ vacuum) r
  unfold moment
  refine (hp.lintegral_comp ht).symm.trans ?_
  refine (lintegral_prod _ (ht.comp hp.measurable).aemeasurable).trans ?_
  refine Eq.trans ?_ (pair_pull h₁ hc h₂ hm h U hy hx r ψ)
  exact lintegral_congr fun z ↦ lintegral_congr fun p ↦
    congrArg (readoutInverseEnergy r)
      (pair_on_graph hd ha L H _ _ (effectWeight 0 h) U z p ψ)

end PEPSProofs.ReadoutBorn.SevenBoundary
