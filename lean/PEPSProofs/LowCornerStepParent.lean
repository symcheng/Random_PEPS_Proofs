import PEPSProofs.LowCornerStepMass
import PEPSProofs.CheckerboardSignedCavityBridge

/-! The parent readout in the normalized coordinates of the original
Gaussian rows. A child of trace zero gives zero on both sides. -/

namespace PEPSProofs.LowCorner

open Matrix ReadoutBorn
open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction numberedObservable)
open scoped Matrix Kronecker

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- Numbered root rows for the selected spectator coordinate `j`.
The same sample determines both the numerator and the normalization. -/
noncomputable def parentRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U : Finset V) (j : c.OtherSelectedEdge x → Direction D) :=
  let B := checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState (gaussianGraphRows z) U)
  let g := checkerboardFullSample c x hx (z x)
  (deletionRowOutput (partialTraceRight B) g).trace.re⁻¹ •
    deletionRowOutput (readRight B (indexedObservable j)) g

private theorem selected_zero (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (h : c.cutGram A U = 0) : c.selectedState A U = 0 := by
  rw [Cut.selectedState, Cut.cutState, h, smul_zero]
  exact (Matrix.partialTraceRightLM (α := c.SelectedEdge → Fin D)
    (β := c.TracedEdge → Fin D)).map_zero

private theorem zero_output {I O S : Type*} (T : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) :
    tensorMapId (δ := S) T 0 = 0 := by
  exact (tensorMapIdLM (δ := S) T).map_zero

private theorem full_contact_normalize (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hU : x ∈ U) :
    let e := (c.splitSelectedFrontier x).symm
    let Z := c.contactLocalOutput x hx A U
    (c.selectedState A U).submatrix e e = Z.trace⁻¹ • Z := by
  by_cases h : ((c.fullDeletion x).cutGram A U).trace ≠ 0
  · exact c.selectedState_eq_contactLocalOutput x hx A U hU h
  have hd := ((c.fullDeletion x).cutGram_posSemidef A U).trace_eq_zero_iff.mp (not_not.mp h)
  have hc : c.cutGram A U = 0 := by
    rw [c.cutGram_glue (c.fullDeletion x) x hx rfl, hd]
    ext
    simp [Cut.glueKernel]
  have hz : c.contactLocalOutput x hx A U = 0 := by
    rw [Cut.contactLocalOutput, Cut.contactInput, selected_zero _ _ _ hd]
    exact zero_output _
  dsimp only
  rw [selected_zero _ _ _ hc, hz, smul_zero]
  rfl

/-- A single selected coordinate is the trace pairing of the normalized
root rows with the lifted observable. -/
theorem coordinate_eq_parentRows [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U : Finset V) (hU : x ∈ U) (q : c.ContactCoordinate x D) :
    let e := (c.splitSelectedFrontier x).symm
    c.contactCoordinateLinear x hx q ((c.selectedState (gaussianGraphRows z) U).submatrix e e) =
      (parentRows c x hx z U q.2 *
        FrontierHaar.bathLift (p * D ^ (c.profile x).2) (numberedObservable q.1)).trace := by
  intro e
  let A := gaussianGraphRows z
  let a := p * D ^ (c.profile x).2
  have hk : 0 < a * D ^ (c.profile x).1 := by
    have := NeZero.pos D
    have := NeZero.pos p
    unfold a
    positivity
  rw [full_contact_normalize c x hx _ U hU, map_smul, smul_eq_mul,
    ← c.contactLocalOutput_trace_ofReal, mul_comm, ← div_eq_mul_inv]
  rw [Cut.contactCoordinateLinear_apply, parentRows, checkerboardChildMarginal_cutState]
  dsimp only
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv,
    mul_comm, ← div_eq_mul_inv]
  rw [← checkerboardBath_pairing_eq_rowOutput hk, ← checkerboardBath_trace_eq_rowOutput hk]
  exact c.numberedRootOutput_ratio_eq_gaussian hk x hx (c.rootSelectedNumberingAt x hx D)
    (c.rootBathNumberingAt x hx D p) z (c.contactInput x hx A U) (c.contactInput x hx A U)
    (numberedObservable q.1) (indexedObservable q.2)

open Classical in
/-- Exact parent error, with the root and all spectators read in the
original Gaussian sample. No assumption on either Gram trace is needed. -/
theorem observedErrorAt_eq_parentRows [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U') :
    c.observedErrorAt (gaussianGraphRows z) U U' =
      ∑ j : c.OtherSelectedEdge x → Direction D, ∑ i : Fin (c.profile x).1 → Direction D,
        ‖((parentRows c x hx z U j - parentRows c x hx z U' j) *
          FrontierHaar.bathLift (p * D ^ (c.profile x).2) (numberedObservable i)).trace‖ ^ 2 := by
  rw [observedErrorAt_comm, c.observedErrorAt_eq_contactCoordinates x hx]
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, coordinate_eq_parentRows c x hx z U hU, coordinate_eq_parentRows c x hx z U' hU',
    Matrix.sub_mul, Matrix.trace_sub, Complex.normSq_eq_norm_sq]

end PEPSProofs.LowCorner
