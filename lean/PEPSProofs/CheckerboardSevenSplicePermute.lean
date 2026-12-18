import PEPSProofs.CheckerboardSevenSpliceRelease
import PEPSProofs.CheckerboardSevenOpenRelabel

/-! Only the joining bonds are permuted. The other pending inputs are untouched. -/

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
  {M P Q J : Type*}

def outgoing (hd : Disjoint R S) (e : Seam G R S) : (RegionCut G S).BoundaryEdge :=
  seedBoundaryEquiv S ⟨e.val,(regionJoiningEdge_boundary R S hd e).2⟩

theorem outgoing_value (hd : Disjoint R S) (H : M → P → Rim G S → Fin D)
    (m : M) (μ : SeamLabels G R S D) (p : P) (e : Seam G R S) :
    port (feed R S H) m (μ,p) (outgoing hd e) = μ e := by
  change (if h : Cross R S e.val then μ ⟨e.val,h⟩ else
    H m p ⟨e.val,(regionJoiningEdge_boundary R S hd e).2⟩) = _
  exact dite_eq_left e.property

def flipSeam (μ ν : SeamLabels G R S D)
    (e : (RegionCut G S).BoundaryEdge) : Equiv.Perm (Fin D) :=
  if h : Cross R S e.val then Equiv.swap (μ ⟨e.val,h⟩) (ν ⟨e.val,h⟩) else Equiv.refl _

theorem flip_value (H : M → P → Rim G S → Fin D)
    (μ ν : SeamLabels G R S D) (m : M) (p : P) :
    (fun e ↦ flipSeam μ ν e (port (feed R S H) m (μ,p) e)) =
      port (feed R S H) m (ν,p) := by
  funext e
  let a := H m p ((seedBoundaryEquiv S).symm e)
  change flipSeam μ ν e (if h : Cross R S e.val then μ ⟨e.val,h⟩ else a) =
    if h : Cross R S e.val then ν ⟨e.val,h⟩ else a
  unfold flipSeam
  split
  · exact Equiv.swap_apply_left _ _
  · rfl

variable [Fintype M] [Fintype P] [Fintype Q]

def receiving (R S : Finset V)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) :=
  hold φ (kernel (RegionCut G S) (port (feed R S H)) t w U)

omit [Fintype M] [Fintype Q] in
theorem receiving_measurable (R S : Finset V)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (o : (M × (RegionCut G S).CutRows D 2) × Q) (μ : SeamLabels G R S D) :
    Measurable (fun z ↦ receiving R S H φ t w U z o μ) := by
  exact hold_measurable φ (kernel_measurable _ _ _ _) o μ

omit [Fintype M] [Fintype Q] in
theorem receiving_relabel (R S : Finset V)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (μ ν : SeamLabels G R S D) (z : gaussianGraphSamples G D 2) (o : (M × (RegionCut G S).CutRows D 2) × Q) :
    receiving R S H φ t w U (relabel (flipSeam μ ν) z) o μ =
      receiving R S H φ t w U z ((o.1.1,relabelOutput (flipSeam μ ν) o.1.2),o.2) ν := by
  unfold receiving hold kernel
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [relabel_amplitude, flip_value]

theorem receiving_same (R S : Finset V)
    (H : M → P → Rim G S → Fin D) (φ : Input P Q)
    (t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (μ ν : SeamLabels G R S D) (r : ℝ) :
    columnMoment (gaussianGraphLaw G D 2) (receiving R S H φ t w U) r μ =
      columnMoment (gaussianGraphLaw G D 2) (receiving R S H φ t w U) r ν := by
  have hm : Measurable (fun z ↦ readoutInverseEnergy r
      (∑ o, ‖receiving R S H φ t w U z o μ‖ ^ 2)) :=
    (measurable_readoutInverseEnergy r).comp (Finset.measurable_fun_sum _ fun o _ ↦
      (receiving_measurable R S H φ t w U o μ).norm.pow_const 2)
  let e := ((Equiv.refl M).prodCongr (relabelOutput (flipSeam μ ν))).prodCongr (Equiv.refl Q)
  unfold columnMoment
  refine ((relabel_law (flipSeam μ ν)).lintegral_comp hm).symm.trans ?_
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  rw [← e.sum_comp (fun o ↦ ‖receiving R S H φ t w U z o ν‖ ^ 2)]
  exact Finset.sum_congr rfl fun o _ ↦ by rw [receiving_relabel]; rfl

end PEPSProofs.ReadoutBorn.SevenBoundary
