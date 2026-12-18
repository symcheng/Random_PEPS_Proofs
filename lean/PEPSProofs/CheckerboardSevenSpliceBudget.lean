import PEPSProofs.CheckerboardSevenSpliceEdges
import PEPSProofs.CheckerboardSevenOpenSegment

/-! The original denominator splits into the outgoing block price and the residual price. -/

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
variable {W : Finset V}

attribute [local instance] closedLabels openLabels labelPair labelOutput

theorem mem_earlier (e : (seedCut (G := G) (W \ T)).BoundaryEdge) :
    e ∈ earlier G T W ↔ e.val ∈ bonds G (W \ T) T := by
  have he := e.property
  have h₁ := @Finset.disjoint_left.mp (Finset.sdiff_disjoint (s := T) (t := W)) e.val.val.1
  have h₂ := @Finset.disjoint_left.mp (Finset.sdiff_disjoint (s := T) (t := W)) e.val.val.2
  rw [mem_bonds, earlier, Finset.mem_filter]
  rw [and_iff_right (Finset.mem_univ e)]
  unfold exposedEndpoint
  simp only [seedCut, IsBoundary] at he
  by_cases h : e.val.val.1 ∉ W \ T
  · rw [dite_eq_left (show e.val.val.1 ∉ (seedCut (G := G) (W \ T)).removed from h)]
    dsimp only
    tauto
  · rw [dite_eq_right (show ¬ e.val.val.1 ∉ (seedCut (G := G) (W \ T)).removed from h)]
    dsimp only
    tauto

def earlierEquiv (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V) :
    ↥(earlier G T W) ≃ ↥(bonds G (W \ T) T) where
  toFun e := ⟨e.val.val, (mem_earlier e.val).mp e.property⟩
  invFun e :=
    let b : (seedCut (G := G) (W \ T)).BoundaryEdge :=
      ⟨e.val, bonds_rim Finset.sdiff_disjoint e.property⟩
    ⟨b, (mem_earlier b).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem earlier_card (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V) :
    (earlier G T W).card = (bonds G (W \ T) T).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (earlierEquiv G T W)

def powers (G : SimpleGraph V) [DecidableRel G.Adj] (R T : Finset V) :=
  (bonds G R T).card + (middle G R).card

def scaleAt (D n : ℕ) : ℂ := (Real.sqrt ((D : ℝ) ^ n) : ℂ)⁻¹

theorem denominator_powers (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V) (D : ℕ) :
    denominator (earlier G T W) D = (D : ℝ) ^ powers G (W \ T) T := by
  rw [denominator, earlier_card, ← pow_add, powers, ← internal_count]

theorem powers_union (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    powers G (R ∪ S) T = powers G R T + (bonds G R S).card + powers G S T := by
  rw [powers, bonds_union, Finset.card_union_of_disjoint (bonds_disjoint hr hs hd),
    middle_card hd, powers, powers]
  omega

theorem scaleAt_add (D a b : ℕ) : scaleAt D (a + b) = scaleAt D a * scaleAt D b := by
  simp only [scaleAt, pow_add, Real.sqrt_mul (by positivity : 0 ≤ (D : ℝ) ^ a),
    Complex.ofReal_mul, mul_inv]

theorem scaleAt_union (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) (D : ℕ) :
    scaleAt D (powers G (R ∪ S) T) =
      scaleAt D (powers G R T + (bonds G R S).card) * scaleAt D (powers G S T) := by
  rw [powers_union hr hs hd, scaleAt_add]

end PEPSProofs.ReadoutBorn.SevenBoundary
