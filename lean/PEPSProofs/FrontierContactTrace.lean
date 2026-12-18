import PEPSProofs.FrontierSpectatorRotation
import PEPSProofs.FrontierContactMatrix

/-! Invariance of the actual deletion normalizers under independent endpoint rotations. -/

open Matrix MeasureTheory
open scoped Matrix BigOperators Kronecker

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Tracing every output of the actual root insertion recovers the ratio of
unnormalized parent and child cut traces, on the same input profile. -/
theorem contactOutput_trace_eq_cutGram_div (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hU : x ∈ U) :
    (Matrix.tensorMapId (bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A)))
      (c.contactInput x hx A U)).trace =
      (c.cutGram A U).trace / ((c.fullDeletion x).cutGram A U).trace := by
  classical
  let d := c.fullDeletion x
  let hd : d.removed = insert x c.removed := rfl
  let K := (d.cutState A U).submatrix (c.splitChildBoundary d x hx hd).symm
    (c.splitChildBoundary d x hx hd).symm
  let L := c.rootChannelRows x hx A U
  let Y := Matrix.tensorMapId (bathChannel L) K
  let e := c.parentMarginalIndex (D := D) x
  let : Fintype ((c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D)) := instFintypeProd _ _
  let : Fintype (((c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)) ×
      ((c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D))) := instFintypeProd _ _
  have hInput : c.contactInput x hx A U = Matrix.partialTraceRight
      (K.submatrix (c.childMarginalIndex x) (c.childMarginalIndex x)) := by
    rw [contactInput, c.selectedState_child_order x hx A U]
    rfl
  have hSelect : Matrix.partialTraceRight (Y.submatrix e e) =
      Matrix.tensorMapId (bathChannel (c.selectedRootRows x L)) (c.contactInput x hx A U) := by
    rw [hInput]
    exact c.tensorMapId_selected_for_cut x L K
  have hGlue : (c.glueKernel d x hx hd (activityOperators A U x) (d.cutState A U)).submatrix
      (c.splitParentBoundary x).symm (c.splitParentBoundary x).symm = Y :=
    c.glueKernel_eq_bathChannel d x hx hd A U (d.cutState A U)
  rw [← c.selectedRootBath_active x hx A U hU]
  change (Matrix.tensorMapId (bathChannel (c.selectedRootRows x L)) (c.contactInput x hx A U)).trace = _
  rw [← hSelect, Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv e, ← hGlue,
    Matrix.trace_submatrix_equiv (c.splitParentBoundary x).symm]
  change (c.glueKernel d x hx hd (activityOperators A U x) (d.cutState A U)).trace =
    (c.cutGram A U).trace / (d.cutGram A U).trace
  rw [cutState, c.glueKernel_smul d x hx hd, ← c.cutGram_glue d x hx hd A U, Matrix.trace_smul]
  exact mul_comm _ _

private theorem trace_kronecker_conj_of_isometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (W : Matrix α α ℂ) (hW : Wᴴ * W = 1)
    (K : Matrix (α × β) (α × β) ℂ) :
    let E := W ⊗ₖ (1 : Matrix β β ℂ)
    (E * K * Eᴴ).trace = K.trace := by
  intro E
  have hE : Eᴴ * E = 1 := by
    simp only [E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hW, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [Matrix.trace_mul_cycle, hE, Matrix.one_mul]

/-- An active endpoint's old augmented row rotation preserves the cut trace
before normalization. -/
theorem cutGram_trace_rotatedEndpointRows (c : Cut G) (A : SiteRows G D p)
    (U : Finset V) (v : c.Remaining) (hv : v.val ∈ U)
    [DecidableEq (c.EndpointRows v D p)] (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) :
    (c.cutGram (c.rotatedEndpointRows v W.val A) U).trace = (c.cutGram A U).trace := by
  classical
  let S : Finset V := {v.val}
  let w : c.AugmentedSite S := ⟨v, Finset.mem_singleton_self _⟩
  have hS : S ⊆ U := Finset.singleton_subset_iff.mpr hv
  let e := (c.augmentedRegisterEquiv (D := D) (p := p) S).trans (c.splitGrouped S w)
  have hTr (B : SiteRows G D p) : (c.cutGram B U).trace =
      ((c.endpointAmplitude B U S w)ᴴ * c.endpointAmplitude B U S w).trace := by
    have hGram := c.endpointGram_eq_augmentedGram B U S w
    change _ = (c.augmentedGram B U S).submatrix e.symm e.symm at hGram
    rw [← c.partialTrace_augmentedGram B U S hS, Matrix.trace_partialTraceRight, hGram,
      Matrix.trace_submatrix_equiv e.symm]
  rw [hTr (c.rotatedEndpointRows v W.val A), hTr A, c.endpointGram_rotate A U S w hv W.val]
  exact trace_kronecker_conj_of_isometry W.val (Matrix.mem_unitaryGroup_iff'.mp W.property) _

/-- The same parent-defined rotation preserves the cut trace after deletion,
including when the rotated endpoint survives next to the root. -/
theorem childCutGram_trace_rotatedEndpointRows (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (A : SiteRows G D p)
    (U : Finset V) (v : c.Remaining) (hv : v.val ∈ U)
    [oldRowEq : DecidableEq (c.EndpointRows v D p)] (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) :
    (d.cutGram (c.rotatedEndpointRows v W.val A) U).trace = (d.cutGram A U).trace := by
  classical
  by_cases h : v.val = x
  · have hA (w : d.Remaining) : c.rotatedEndpointRows v W.val A w.val = A w.val := by
      apply Function.update_of_ne
      intro hw
      apply w.property
      exact (congrArg (fun r : Finset V ↦ w.val ∈ r) hd).mpr
        (Finset.mem_insert.mpr (Or.inl (hw.trans h)))
    unfold cutGram
    rw [d.cutAmplitude_congr hA (fun _ ↦ Iff.rfl)]
  · let w : d.Remaining := ⟨v.val, by
      rw [hd]
      intro hv'
      exact (Finset.mem_insert.mp hv').elim h v.property⟩
    let _ : DecidableEq (c.EndpointRows (c.beforeDeletion d x hd w) D p) := oldRowEq
    let L := c.spectatorLiftUnitary d x hx hd w W
    have hRotation := c.rotatedEndpointRows_spectatorLift d x hx hd w W.val A
    calc
      _ = (d.cutGram (d.rotatedEndpointRows w L.val A) U).trace := by
        apply congrArg (fun B ↦ (d.cutGram B U).trace)
        rw [c.spectatorLiftUnitary_val d x hx hd w W]
        exact hRotation
      _ = _ := d.cutGram_trace_rotatedEndpointRows A U w hv L

/-- Both original-law traces stay fixed under every finite series of parent
rotations at selected endpoints active in the measured profile. -/
theorem cutTraces_rotateSeries (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (U S : Finset V) (hS : S ⊆ U)
    (as : c.EndpointOperations S D p) (z : gaussianGraphSamples G D p) :
    let A := gaussianGraphRows z
    let B := gaussianGraphRows (c.rotateGraphSeries S as z)
    (c.cutGram B U).trace = (c.cutGram A U).trace ∧
      (d.cutGram B U).trace = (d.cutGram A U).trace := by
  induction as with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    dsimp only at ih ⊢
    rw [rotateGraphSeries, Function.comp_apply, c.rotateGraphEndpoint_rows]
    exact ⟨(c.cutGram_trace_rotatedEndpointRows _ U a.1.val (hS a.1.property) a.2).trans ih.1,
      (c.childCutGram_trace_rotatedEndpointRows d x hx hd _ U a.1.val (hS a.1.property) a.2).trans ih.2⟩

end

end PEPSProofs.FrontierFive.Cut
