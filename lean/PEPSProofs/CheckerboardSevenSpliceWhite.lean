import PEPSProofs.CheckerboardSevenSpliceRotate

/-! A marked outgoing edge at an active white vertex delivers an independent donor. -/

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
attribute [local instance] pivotAux

variable {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

omit [Fintype K] [Fintype J] in
theorem pivot_rotate (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (ψ : Input B J) (e : IncidentEdge G u.val) (he : e.val = a.val) (hu : u.val ∈ U)
    (hw : ∀ p, w u.val p = w u.val 0) (A : Rotation D) (z : gaussianGraphSamples G D 2) :
    spin 1 (pivot hd a u L s w U ψ (turnSite e A z)) = spin A (pivot hd a u L s w U ψ z) := by
  ext ⟨⟨b,d⟩,p,m,k,j⟩
  let F (x : gaussianGraphSamples G D 2) (i : B) (l : Leg D) :=
    net R (feed R S L) s w U x (m,(rowSlot G D u).symm (.inl l.1,k))
      ((sortBonds hd a D).symm (b,l.2),i)
  rw [pivot, focus_entry]
  exact sum_twist A (fun i ↦ ψ (i,j)) (F (turnSite e A z)) (F z)
    (fun i ↦ net_twist hd b L s w U e he hu hw A z m k i) (p,d)

omit [Fintype K] [Fintype J] in
theorem pivot_covariant (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (ψ : Input B J) (e : IncidentEdge G u.val) (he : e.val = a.val) (hu : u.val ∈ U)
    (hw : ∀ p, w u.val p = w u.val 0) :
    Covariant (gaussianGraphLaw G D 2) (pivot hd a u L s w U ψ) := by
  exact fun A ↦ ⟨turnSite e A,turnSite_preserving e A,pivot_rotate hd L s w U ψ e he hu hw A⟩

variable {M P Q : Type*} [Fintype M] [Fintype P] [Fintype Q]

theorem white_transfer [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) (φ : Input P Q) (e : IncidentEdge G u.val)
    (he : e.val = a.val) (hu : u.val ∈ U) (hw : ∀ p, w u.val p = w u.val 0)
    (hφ : ‖φ‖ = 1) (hr : 1 ≤ r) :
    moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach φ ψ) ≤
      blockCost R S L s w U r ψ * nextMoment (others a) (mark a H) φ t w U r := by
  exact marked_transfer hd a u L H s t w U r ψ φ hu hφ hr
    (pivot_covariant hd L s w U ψ e he hu hw)

theorem charge_white {W : Finset V} (hW : W \ T = R ∪ S) (hd : Disjoint R S)
    (h : V → Option (Fin 2)) (U : Finset V) (e : IncidentEdge G u.val)
    (he : e.val = a.val) (hu : u.val ∈ U) (hw : h u.val = none) :
    charge G T W h U ≤ charge G (S ∪ T) W h U *
      nextMoment (D := 7) (others a) (mark a (start S T)) vacuum (scaleAt 7 (powers G S T))
        (effectWeight 0 h) U (8 / 3) := by
  apply charge_marked hW hd a u h U hu
  apply pivot_covariant _ _ _ _ _ _ e he hu
  intro p
  simp [effectWeight,hw]

end PEPSProofs.ReadoutBorn.SevenBoundary
