import PEPSProofs.FrontierSelectedChannel

/-! A deletion with no fresh input legs has an independent output state. -/

open scoped Matrix Kronecker

namespace PEPSProofs.FrontierFive

variable {I O S : Type*} [Fintype I] [Fintype O] [Fintype S] [DecidableEq I] [DecidableEq O]

omit [Fintype O] [Fintype S] [DecidableEq O] in
private theorem tensorMapId_uniqueInput [Unique I]
    (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) (T : Matrix (I × S) (I × S) ℂ) :
    Matrix.tensorMapId Φ T = Φ 1 ⊗ₖ Matrix.partialTraceLeft T := by
  classical
  ext ⟨a, s⟩ ⟨b, t⟩
  have hslice : Matrix.bipartiteSlice T s t = Matrix.partialTraceLeft T s t • (1 : Matrix I I ℂ) := by
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp only [Matrix.bipartiteSlice, Matrix.partialTraceLeft_apply,
      Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  rw [Matrix.tensorMapId_apply, hslice, map_smul, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, mul_comm]

omit [DecidableEq O] in
/-- After normalization the fresh-input-free update is a tensor product of
the normalized root output with the old selected spectators. -/
theorem normalized_tensorMapId_uniqueInput [Unique I]
    (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) (T : Matrix (I × S) (I × S) ℂ) (htrace : T.trace = 1) :
    let Z := Matrix.tensorMapId Φ T
    Z.trace⁻¹ • Z = ((Φ 1).trace⁻¹ • Φ 1) ⊗ₖ Matrix.partialTraceLeft T := by
  dsimp only
  rw [tensorMapId_uniqueInput, Matrix.trace_kronecker, Matrix.trace_partialTraceLeft,
    htrace, mul_one, Matrix.smul_kronecker]

namespace Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

theorem freshEdge_isEmpty_of_freshNeighbors_empty (c : Cut G) (x : V)
    (h : c.freshNeighbors x = ∅) : IsEmpty (c.FreshEdge x) := by
  refine ⟨fun e ↦ ?_⟩
  let v := e.val.val.val.1
  let w := e.val.val.val.2
  have hadj : G.Adj v w := e.val.val.property.2
  have ho : v ∉ c.removed ∧ w ∉ c.removed := e.val.property
  rcases e.property with hv | hw
  · rw [← hv] at h
    have hm : w ∈ c.freshNeighbors v := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, ho.2⟩
    exact Finset.notMem_empty w (h ▸ hm)
  · rw [← hw] at h
    have hm : v ∈ c.freshNeighbors w := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w v).mpr hadj.symm, ho.1⟩
    exact Finset.notMem_empty v (h ▸ hm)

/-- Actual selected states factor when the root has no surviving neighbors. -/
theorem selectedState_detached_factor (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (h : c.freshNeighbors x = ∅)
    (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let Φ := bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U))
    let T := ((c.fullDeletion x).selectedState A U).submatrix (c.splitDeletionSelected x hx).symm
      (c.splitDeletionSelected x hx).symm
    (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm =
      ((Φ 1).trace⁻¹ • Φ 1) ⊗ₖ Matrix.partialTraceLeft T := by
  classical
  let _ := c.freshEdge_isEmpty_of_freshNeighbors_empty x h
  intro Φ T
  rw [c.selectedState_eq_bathChannel x hx A U hchild]
  exact normalized_tensorMapId_uniqueInput Φ T ((Matrix.trace_submatrix_equiv _ _).trans
    ((c.fullDeletion x).selectedState_trace A U hchild))

end Cut

end PEPSProofs.FrontierFive
