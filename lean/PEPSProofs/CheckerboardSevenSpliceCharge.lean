import PEPSProofs.CheckerboardSevenSpliceRecords
import PEPSProofs.CheckerboardSevenSpliceRefresh

/-! Split the original fixed-column integral with its actual powers of D. -/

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

def blockOutput (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) [NeZero D] (R S T : Finset V)
    (w : V → Fin 2 → ℝ) (U : Finset V) :=
  launch (G := G) R S (start R T) (scaleAt D (powers G R T + (bonds G R S).card)) w U
    (D := D) vacuum

def restKernel (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) [NeZero D]
    (R S T : Finset V) (w : V → Fin 2 → ℝ) (U : Finset V) :=
  kernel (RegionCut G S) (port (feed R S (start S T))) (scaleAt D (powers G S T)) w U (D := D)

theorem block_measurable (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) [NeZero D]
    (R S T : Finset V) (w : V → Fin 2 → ℝ) (U : Finset V) :
    Measurable (blockOutput G D R S T w U) := by
  exact launch_measurable _ _ _ _ _ _ _

theorem initial_union [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    initial G D (R ∪ S) T w U r =
      ∫⁻ x, moment (gaussianGraphLaw G D 2) (restKernel G D R S T w U) r
        (attach vacuum (blockOutput G D R S T w U x)) ∂gaussianGraphLaw G D 2 := by
  unfold initial
  have he : moment (gaussianGraphLaw G D 2)
      (net (R ∪ S) (start (R ∪ S) T) (scaleAt D (powers G (R ∪ S) T)) w U) r vacuum =
      moment (gaussianGraphLaw G D 2)
        (net (R ∪ S) (merge (start R T) (start S T)) (scaleAt D (powers G (R ∪ S) T)) w U)
        r (attach vacuum vacuum) :=
    lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) (initial_energy hr hs hd w U z)
  rw [he, scaleAt_union hr hs hd, net_moment]
  exact kernel_union_moment hd _ _ _ _ w U r vacuum vacuum

def splitCost (G : SimpleGraph V) [DecidableRel G.Adj] (R S T : Finset V)
    (h : V → Option (Fin 2)) (U : Finset V) :=
  ∫⁻ x, moment (gaussianGraphLaw G 7 2)
    (restKernel G 7 R S T (effectWeight 0 h) U) (8 / 3)
    (attach vacuum (blockOutput G 7 R S T (effectWeight 0 h) U x)) ∂gaussianGraphLaw G 7 2

/-- No assumption on the activities or the history. In particular the same
split works for the mixed and fully traced moments, even at a zero sample. -/
theorem charge_split {W : Finset V} (he : W \ T = R ∪ S) (hd : Disjoint R S)
    (h : V → Option (Fin 2)) (U : Finset V) :
    charge G T W h U = splitCost G R S T h U := by
  have hT : Disjoint (R ∪ S) T := he ▸ Finset.sdiff_disjoint
  rw [charge_initial, he]
  exact initial_union (hT.mono_left Finset.subset_union_left)
    (hT.mono_left Finset.subset_union_right) hd _ U _

theorem charge_take {W : Finset V} (hr : R ⊆ W \ T)
    (h : V → Option (Fin 2)) (U : Finset V) :
    charge G T W h U = splitCost G R ((W \ T) \ R) T h U := by
  exact charge_split (Finset.union_sdiff_of_subset hr).symm Finset.disjoint_sdiff h U

end PEPSProofs.ReadoutBorn.SevenBoundary
