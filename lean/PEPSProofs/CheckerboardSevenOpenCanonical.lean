import PEPSProofs.CheckerboardSevenOpenRelabel

/-! A single fixed input suffices, even with inactive sites and closed legs. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {C : Finset V}

attribute [local instance] closedLabels openLabels labelPair labelOutput

def swapOpen (S : Finset (seedCut (G := G) C).BoundaryEdge) (b b' : OpenBoundary S D)
    (e : (seedCut (G := G) C).BoundaryEdge) : Equiv.Perm (Fin D) :=
  if h : e ∈ S then Equiv.refl _ else Equiv.swap (b ⟨e, h⟩) (b' ⟨e, h⟩)

omit [Fintype V] [DecidableRel G.Adj] in
theorem swapOpen_apply (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (b b' : OpenBoundary S D) (k : ClosedBoundary S D) (e : (seedCut (G := G) C).BoundaryEdge) :
    swapOpen S b b' e ((splitDimerBoundary S D).symm (k, b) e) =
      (splitDimerBoundary S D).symm (k, b') e := by
  unfold swapOpen
  split
  · rename_i h
    have h₁ (t : OpenBoundary S D) : (splitDimerBoundary S D).symm (k, t) e = k ⟨e, h⟩ :=
      congrFun (congrArg Prod.fst ((splitDimerBoundary S D).apply_symm_apply (k, t))) ⟨e, h⟩
    rw [h₁, h₁, Equiv.refl_apply]
  · rename_i h
    have h₂ (t : OpenBoundary S D) : (splitDimerBoundary S D).symm (k, t) e = t ⟨e, h⟩ :=
      congrFun (congrArg Prod.snd ((splitDimerBoundary S D).apply_symm_apply (k, t))) ⟨e, h⟩
    rw [h₂, h₂, Equiv.swap_apply_left]

def swapInside (S : Finset (seedCut (G := G) C).BoundaryEdge) (b b' : OpenBoundary S D)
    (e : (seedCut (G := G) Cᶜ).BoundaryEdge) : Equiv.Perm (Fin D) :=
  swapOpen S b b' ((seedBoundaryEquiv C).symm e)

omit [DecidableRel G.Adj] in
theorem swap_labels (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (b b' : OpenBoundary S D) (k : ClosedBoundary S D) :
    (fun e ↦ swapInside S b b' e (labels S D k b e)) = labels S D k b' := by
  funext e
  exact swapOpen_apply S b b' k ((seedBoundaryEquiv C).symm e)

theorem swap_norm (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (b b' : OpenBoundary S D) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) :
    (∑ o, ‖testKernel S D w U (relabel (swapInside S b b') z) o b‖ ^ 2) =
      ∑ o, ‖testKernel S D w U z o b'‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp (relabelOutput (swapInside S b b'))
    (fun o ↦ ‖testKernel S D w U z (k, o) b'‖ ^ 2)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  unfold testKernel kernel
  rw [relabel_amplitude, swap_labels]

theorem column_eq (S : Finset (seedCut (G := G) C).BoundaryEdge)
    (b b' : OpenBoundary S D) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    columnMoment (gaussianGraphLaw G D 2) (testKernel S D w U) r b =
      columnMoment (gaussianGraphLaw G D 2) (testKernel S D w U) r b' := by
  have hm : Measurable (fun z ↦ readoutInverseEnergy r
      (∑ o, ‖testKernel S D w U z o b‖ ^ 2)) :=
    (measurable_readoutInverseEnergy r).comp (Finset.measurable_fun_sum _ fun o _ ↦
      (kernel_measurable (labels S D) _ w U o b).norm.pow_const 2)
  unfold columnMoment
  rw [← (relabel_law (swapInside S b b')).lintegral_comp hm]
  exact lintegral_congr fun z ↦ congrArg _ (swap_norm S b b' w U z)

/-- One concrete input on every open bond. No averaging over those labels. -/
def ZeroColumn (S : Finset (seedCut (G := G) C).BoundaryEdge) (D : ℕ) [NeZero D]
    (q : ℝ) (h : V → Option (Fin 2)) (U : Finset V) (r : ℝ) (M : ℝ≥0∞) : Prop :=
  columnMoment (gaussianGraphLaw G D 2) (testKernel S D (effectWeight q h) U) r
    (fun _ ↦ 0) ≤ M

theorem ratio_of_zero [NeZero D] (S : Finset (seedCut (G := G) C).BoundaryEdge)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {h : V → Option (Fin 2)} {U : Finset V}
    (hc : Closed S U) {r : ℝ} (hr : 1 ≤ r) {M : ℝ≥0∞} (hM : ZeroColumn S D q h U r M) :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) r M := by
  refine ratio_of_columns S (NeZero.pos D) hq hq₁ hc hr ?_
  intro b
  exact (column_eq S b (fun _ ↦ 0) _ _ _).trans_le hM

end PEPSProofs.ReadoutBorn.SevenBoundary
