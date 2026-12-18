import PEPSProofs.CheckerboardSevenSpliceFocus

/-! Extract two physical rows at a chosen active vertex of the actual sending region. -/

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
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

abbrev OtherRows (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (u : R) :=
  (v : {v : R // v ≠ u}) → Fin 2 ⊕ SiteIndex G D v.val.val

def rowSlot (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (u : R) :
    Output G D R ≃ (Fin 2 ⊕ SiteIndex G D u.val) × OtherRows G D u :=
  Equiv.piSplitAt u (fun v : R ↦ Fin 2 ⊕ SiteIndex G D v.val)

def physicalOrder (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (u : R) (K J : Type*) :
    (Fin 2 ⊕ SiteIndex G D u.val) × (K × OtherRows G D u × J) ≃
      (K × Output G D R) × J where
  toFun p := ((p.2.1,(rowSlot G D u).symm (p.1,p.2.2.1)),p.2.2.2)
  invFun t := ((rowSlot G D u t.1.2).1, t.1.1, (rowSlot G D u t.1.2).2,t.2)
  left_inv p := by simp
  right_inv t := by simp

omit [Fintype V] [Fintype K] [Fintype J] in
theorem physical_at (u : R) (p : Fin 2 ⊕ SiteIndex G D u.val)
    (j : K × OtherRows G D u × J) :
    (physicalOrder G D u K J (p,j)).1.2 u = p := by
  exact congrArg Prod.fst ((rowSlot G D u).apply_symm_apply (p,j.2.1))

omit [Fintype K] [Fintype B] in
theorem active_vanish (u : R) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (hu : u.val ∈ U)
    (z : gaussianGraphSamples G D 2) (k : K) (σ : Output G D R) (b : B) (i : SiteIndex G D u.val)
    (hσ : σ u = .inr i) : net R L s w U z (k,σ) b = 0 := by
  rw [net, graphOpenRegionNetwork_eq_sum_internal]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
    Finset.prod_eq_zero (Finset.mem_univ u) ?_)
  simp only [physicalField, partialAmplitude, hu, ite_true, hσ]

omit [Fintype K] [Fintype J] in
theorem launch_vanish (u : R) (S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (hu : u.val ∈ U)
    (ψ : Input B J) (z : gaussianGraphSamples G D 2) (μ : SeamLabels G R S D)
    (i : SiteIndex G D u.val) (j : K × OtherRows G D u × J) :
    launch R S L s w U ψ z (μ,physicalOrder G D u K J (.inr i,j)) = 0 := by
  refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
  exact active_vanish u (feed R S L) s w U hu z _ _ _ i (physical_at u (.inr i) j)

attribute [local instance] looseIndices

def pivot (hd : Disjoint R S) (a : Seam G R S) (u : R)
    (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J)
    (z : gaussianGraphSamples G D 2) :=
  focus (sortBonds hd a D) (physicalOrder G D u K J) (launch R S L s w U ψ z)

theorem measurable_pivot (hd : Disjoint R S) (a : Seam G R S) (u : R)
    (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J) :
    Measurable (pivot hd a u L s w U ψ) := by
  exact (measurable_focus _ _).comp (launch_measurable R S L s w U ψ)

local instance pivotAux (K J : Type*) [Fintype K] [Fintype J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (u : R) :
    Fintype (K × OtherRows G D u × J) := instFintypeProd _ _

theorem pivot_norm (hd : Disjoint R S) (a : Seam G R S) (u : R)
    (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J)
    (hu : u.val ∈ U) (z : gaussianGraphSamples G D 2) :
    ‖pivot hd a u L s w U ψ z‖ = ‖launch R S L s w U ψ z‖ := by
  exact focus_norm _ _ _ (launch_vanish u S L s w U hu ψ z)

theorem pivot_energy (hd : Disjoint R S) (a : Seam G R S) (u : R)
    (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J)
    (hu : u.val ∈ U) (z : gaussianGraphSamples G D 2) {O : Type*} [Fintype O]
    (A : O → Loose (others a) D × Fin D → ℂ) :
    energy A (carry (sortBonds hd a D) (launch R S L s w U ψ z)) =
      energy A (spin 1 (pivot hd a u L s w U ψ z)) := by
  exact focus_energy _ _ _ (launch_vanish u S L s w U hu ψ z) A

end PEPSProofs.ReadoutBorn.SevenBoundary
