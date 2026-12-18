import PEPSProofs.CheckerboardSevenSpliceInvariant
import PEPSProofs.CheckerboardSevenSpliceScalar

/-! Apply the Haar comparison directly to the weighted cut and its unconditional cost. -/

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
variable [Fintype K] [Fintype M] [Fintype B] [Fintype P] [Fintype J] [Fintype Q]

attribute [local instance] looseIndices pivotAux

theorem active_union [NeZero D] (hd : Disjoint R S) (a : Seam G R S) (u : R)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) (φ : Input P Q) (hu : u.val ∈ U) :
    moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach φ ψ) =
      ∫⁻ x, moment (gaussianGraphLaw G D 2) (frontier (others a) (mark a H) φ t w U) r
        (spin 1 (pivot hd a u L s w U ψ x)) ∂gaussianGraphLaw G D 2 := by
  refine (marked_union hd a L H s t w U r ψ φ).trans ?_
  refine lintegral_congr fun x ↦ lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  exact pivot_energy hd a u L s w U ψ hu x _

theorem marked_transfer [NeZero D] (hd : Disjoint R S) (a : Seam G R S) (u : R)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) (φ : Input P Q) (hu : u.val ∈ U)
    (hφ : ‖φ‖ = 1) (hr : 1 ≤ r)
    (hc : Covariant (gaussianGraphLaw G D 2) (pivot hd a u L s w U ψ)) :
    moment (gaussianGraphLaw G D 2)
      (kernel (RegionCut G (R ∪ S)) (port (merge L H)) (s * t) w U) r (attach φ ψ) ≤
      blockCost R S L s w U r ψ * nextMoment (others a) (mark a H) φ t w U r := by
  rw [active_union hd a u L H s t w U r ψ φ hu]
  have h := invariant_front (others a) (mark a H) φ t w U hφ hr
    (measurable_pivot hd a u L s w U ψ) hc
  simp_rw [pivot_norm hd a u L s w U ψ hu] at h
  exact h

theorem initial_marked [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (a : Seam G R S) (u : R) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hu : u.val ∈ U) {r : ℝ} (h : 1 ≤ r)
    (hc : Covariant (gaussianGraphLaw G D 2) (pivot hd a u (start R T)
      (scaleAt D (powers G R T + (bonds G R S).card)) w U vacuum)) :
    initial G D (R ∪ S) T w U r ≤
      initial G D R (S ∪ T) w U r *
        nextMoment (D := D) (others a) (mark a (start S T)) vacuum (scaleAt D (powers G S T)) w U r := by
  let s := scaleAt D (powers G R T + (bonds G R S).card)
  let t := scaleAt D (powers G S T)
  have hm := marked_transfer hd a u (start R T) (start S T) s t w U r
    vacuum vacuum hu vacuum_norm h hc
  rw [← net_moment, cost_initial hr hs hd] at hm
  refine le_trans (le_of_eq ?_) hm
  unfold initial
  rw [scaleAt_union hr hs hd]
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  have he := initial_energy hr hs hd w U z
  rw [scaleAt_union hr hs hd] at he
  exact he

theorem charge_marked {W : Finset V} (he : W \ T = R ∪ S) (hd : Disjoint R S)
    (a : Seam G R S) (u : R) (h : V → Option (Fin 2)) (U : Finset V) (hu : u.val ∈ U)
    (hc : Covariant (gaussianGraphLaw G 7 2) (pivot hd a u (start R T)
      (scaleAt 7 (powers G R T + (bonds G R S).card)) (effectWeight 0 h) U vacuum)) :
    charge G T W h U ≤ charge G (S ∪ T) W h U *
      nextMoment (D := 7) (others a) (mark a (start S T)) vacuum (scaleAt 7 (powers G S T))
        (effectWeight 0 h) U (8 / 3) := by
  have hT : Disjoint (R ∪ S) T := he ▸ Finset.sdiff_disjoint
  have hh : W \ (S ∪ T) = R := by
    ext v
    have h₁ := @Finset.disjoint_left.mp hd v
    have h₂ := @Finset.disjoint_left.mp hT v
    have h₃ := Finset.ext_iff.mp he v
    simp only [Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  rw [charge_initial, charge_initial, he, hh]
  exact initial_marked (hT.mono_left Finset.subset_union_left)
    (hT.mono_left Finset.subset_union_right) hd a u _ U hu (by norm_num) hc

end PEPSProofs.ReadoutBorn.SevenBoundary
