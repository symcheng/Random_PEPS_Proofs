import PEPSProofs.FrontierExteriorRestore

/-! The numbered exterior readout retains every actual exterior leg. -/

open scoped Matrix

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p n : ℕ}

theorem exteriorCut_isSelected (X : Finset V) (e : (exteriorCut G X).BoundaryEdge) :
    (exteriorCut G X).IsSelected e := by
  rcases e.property with h | h
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.val.property.2.symm, h.2, h.1⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.val.property.2, h.1, h.2⟩)

def exteriorAllLabels (X : Finset V) : ((exteriorCut G X).SelectedEdge → Fin 5) ≃
    ((exteriorCut G X).BoundaryEdge → Fin 5) :=
  (Equiv.subtypeUnivEquiv (exteriorCut_isSelected X)).arrowCongr (Equiv.refl _)

theorem exteriorCut_selectedState_eq_cutState (X : Finset V) (A : SiteRows G 5 p) (U : Finset V) :
    let c := exteriorCut G X
    c.selectedState A U = (c.cutState A U).submatrix (exteriorAllLabels X) (exteriorAllLabels X) := by
  intro c
  let _ : IsEmpty c.TracedEdge := ⟨fun e ↦ e.property (exteriorCut_isSelected X e.val)⟩
  classical
  ext i j
  simp only [Cut.selectedState, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    Finset.univ_unique, Finset.sum_singleton]
  have he (s : c.SelectedEdge → Fin 5) (t : c.TracedEdge → Fin 5) :
      (c.splitBoundary.symm (s, t)) = exteriorAllLabels X s := by
    funext e
    simp [Cut.splitBoundary, Equiv.piEquivPiSubtypeProd, exteriorAllLabels, c, exteriorCut_isSelected]
  exact congrArg₂ (fun s t ↦ c.cutState A U s t) (he i _) (he j _)

theorem exteriorDistance_eq_full (X : Finset V) (order : Fin n ≃ (exteriorCut G X).selected)
    (U U' : Finset V) (x : gaussianGraphSamples G 5 p) :
    let c := exteriorCut G X
    c.exteriorDistance order U U' x = Matrix.rectangularTraceNorm
      (c.cutState (gaussianGraphRows x) U' - c.cutState (gaussianGraphRows x) U) := by
  intro c
  let M := c.cutState (gaussianGraphRows x) U' - c.cutState (gaussianGraphRows x) U
  let e := (c.numberedBoundaryIndex order).trans (exteriorAllLabels X)
  have he (W : Finset V) : c.numberedBoundaryState order (gaussianGraphRows x) W =
      (c.cutState (gaussianGraphRows x) W).submatrix e e := by
    simp only [Cut.numberedBoundaryState, exteriorCut_selectedState_eq_cutState, c, e,
      Matrix.submatrix_submatrix, Equiv.coe_trans]
  unfold Cut.exteriorDistance
  rw [he U', he U, ← Matrix.rectangularTraceNorm_square]
  change Matrix.rectangularTraceNorm (Matrix.reindex e.symm e.symm M) = Matrix.rectangularTraceNorm M
  rw [Matrix.rectangularTraceNorm_reindex]

end PEPSProofs.FrontierFive
