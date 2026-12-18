import PEPSProofs.FrontierGraphChannel

/-! The selected graph frontier after a local deletion, with traced bath and spectator labels. -/

open scoped Matrix BigOperators Kronecker

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

instance (c : Cut G) (x : V) : Fintype (c.RootSelectedEdge x → Fin D) := by
  classical
  exact Pi.instFintype

instance (c : Cut G) (x : V) : Fintype (c.OtherSelectedEdge x → Fin D) := by
  classical
  exact Pi.instFintype

instance (c : Cut G) (x : V) : Fintype (c.RootTracedEdge x → Fin D) := by
  classical
  exact Pi.instFintype

instance (c : Cut G) (x : V) : Fintype (c.OtherTracedEdge x → Fin D) := by
  classical
  exact Pi.instFintype

instance (c : Cut G) (x : V) {B : Type*} [Fintype B] :
    Fintype ((c.RootTracedEdge x → Fin D) × B) :=
  instFintypeProd _ _

/-- The retained parent labels followed by the traced labels, converted to the root-spectator order. -/
def parentMarginalIndex (c : Cut G) (x : V) :
    ((c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)) ×
      ((c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D)) ≃
    (c.RootOpenEdge x → Fin D) × (c.OtherOpenEdge x → Fin D) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    ((c.splitRootSelection x).symm.prodCongr (c.splitOtherSelection x).symm)

/-- Combining the retained child labels with its separately traced spectator labels. -/
def childMarginalIndex (c : Cut G) (x : V) :
    ((c.FreshEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)) × (c.OtherTracedEdge x → Fin D) ≃
    (c.FreshEdge x → Fin D) × (c.OtherOpenEdge x → Fin D) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (c.splitOtherSelection x).symm)

/-- The selected parent state is the marginal in which the retained root and spectator labels come first. -/
theorem selectedState_parent_order (c : Cut G) (x : V) (A : SiteRows G D p) (U : Finset V) :
    (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm =
      Matrix.partialTraceRight ((c.cutState A U).submatrix
        ((c.splitParentBoundary x).symm ∘ c.parentMarginalIndex x)
        ((c.splitParentBoundary x).symm ∘ c.parentMarginalIndex x)) := by
  let : Fintype ((c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D)) := instFintypeProd _ _
  ext a b
  simp only [Matrix.submatrix_apply, selectedState, Matrix.partialTraceRight_apply, Function.comp_apply]
  rw [← (c.splitTracedFrontier x).symm.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [c.parentBoundary_separate, c.parentBoundary_separate]
  rfl

/-- The selected child state is the marginal in which the fresh inputs and retained spectators come first. -/
theorem selectedState_child_order (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    ((c.fullDeletion x).selectedState A U).submatrix (c.splitDeletionSelected x hx).symm
        (c.splitDeletionSelected x hx).symm =
      Matrix.partialTraceRight (((c.fullDeletion x).cutState A U).submatrix
        ((c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm ∘ c.childMarginalIndex x)
        ((c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm ∘ c.childMarginalIndex x)) := by
  ext a b
  simp only [Matrix.submatrix_apply, selectedState, Matrix.partialTraceRight_apply, Function.comp_apply]
  rw [← (c.splitDeletionTraced x hx).symm.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [c.fullDeletionBoundary_separate, c.fullDeletionBoundary_separate]
  rfl

/-- Move the traced old root legs to the bath and keep the selected root outputs. -/
def selectedRootRows {B : Type*} (c : Cut G) (x : V)
    (L : Matrix ((c.RootOpenEdge x → Fin D) × B) (c.FreshEdge x → Fin D) ℂ) :
    Matrix ((c.RootSelectedEdge x → Fin D) × ((c.RootTracedEdge x → Fin D) × B))
      (c.FreshEdge x → Fin D) ℂ :=
  L.submatrix (fun j ↦ ((c.splitRootSelection x).symm (j.1, j.2.1), j.2.2)) id

theorem tensorMapId_selected_for_cut {B : Type*} [Fintype B] (c : Cut G) (x : V)
    (L : Matrix ((c.RootOpenEdge x → Fin D) × B) (c.FreshEdge x → Fin D) ℂ)
    (K : Matrix ((c.FreshEdge x → Fin D) × (c.OtherOpenEdge x → Fin D))
      ((c.FreshEdge x → Fin D) × (c.OtherOpenEdge x → Fin D)) ℂ) :
    Matrix.partialTraceRight
      ((Matrix.tensorMapId (bathChannel L) K).submatrix (c.parentMarginalIndex x)
        (c.parentMarginalIndex x)) =
    Matrix.tensorMapId (bathChannel (c.selectedRootRows x L))
      (Matrix.partialTraceRight (K.submatrix (c.childMarginalIndex x) (c.childMarginalIndex x))) := by
  let K' := K.submatrix
    ((Equiv.refl (c.FreshEdge x → Fin D)).prodCongr (c.splitOtherSelection x).symm)
    ((Equiv.refl (c.FreshEdge x → Fin D)).prodCongr (c.splitOtherSelection x).symm)
  exact tensorMapId_bathChannel_partialTrace L K' (c.splitRootSelection x).symm

instance (c : Cut G) (x : V) :
    Fintype ((c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)) :=
  instFintypeProd _ _

/-- The selected parent is the normalized bath-traced local channel applied to
the full child's selected inputs, with the old spectators retained. -/
theorem selectedState_eq_bathChannel (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let R := Matrix.tensorMapId (bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U)))
      (((c.fullDeletion x).selectedState A U).submatrix (c.splitDeletionSelected x hx).symm
        (c.splitDeletionSelected x hx).symm)
    (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm =
      R.trace⁻¹ • R := by
  let : Fintype ((c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D)) :=
    instFintypeProd _ _
  let : Fintype (((c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)) ×
      ((c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D))) := instFintypeProd _ _
  dsimp only
  rw [c.selectedState_parent_order, ← Matrix.submatrix_submatrix,
    c.cutState_eq_bathChannel (c.fullDeletion x) x hx rfl A U hchild]
  let K := ((c.fullDeletion x).cutState A U).submatrix
    (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm
    (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm
  let Z := Matrix.tensorMapId (bathChannel (c.rootChannelRows x hx A U)) K
  have hR := c.tensorMapId_selected_for_cut x (c.rootChannelRows x hx A U) K
  have hc := c.selectedState_child_order x hx A U
  change Matrix.partialTraceRight (Z.trace⁻¹ • Z.submatrix (c.parentMarginalIndex x)
    (c.parentMarginalIndex x)) = _
  rw [Matrix.partialTraceRight_smul]
  rw [← Matrix.trace_submatrix_equiv (c.parentMarginalIndex x) Z,
    ← Matrix.trace_partialTraceRight, hR]
  have hk :
      Matrix.partialTraceRight (K.submatrix (c.childMarginalIndex x) (c.childMarginalIndex x)) =
      ((c.fullDeletion x).selectedState A U).submatrix (c.splitDeletionSelected x hx).symm
        (c.splitDeletionSelected x hx).symm := hc.symm
  rw [hk]

/-- In the active branch use exactly the physical and traced root virtual
labels as the bath of the selected channel. -/
theorem selectedRootBath_active (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hactive : x ∈ U) :
    bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U)) =
      bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A)) := by
  apply LinearMap.ext
  intro K
  have hl := bathChannel_output_partialTrace (c.rootChannelRows x hx A U) K
    (c.splitRootSelection x).symm
  have hr := bathChannel_output_partialTrace (c.activeRootChannelRows x hx A) K
    (c.splitRootSelection x).symm
  change _ = bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U)) K at hl
  change _ = bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A)) K at hr
  rw [← hr, ← hl, c.bathChannel_activeRoot x hx A U hactive]

private theorem scalar_identity_marginal {P B R : Type*} [Fintype B]
    [DecidableEq P] [DecidableEq B] [DecidableEq R] (e : P × B ≃ R) (z : ℂ) :
    Matrix.partialTraceRight ((z • (1 : Matrix R R ℂ)).submatrix e e) =
      ((Fintype.card B : ℂ) * z) • (1 : Matrix P P ℂ) := by
  change Matrix.partialTraceRight (z • (1 : Matrix R R ℂ).submatrix e e) = _
  rw [Matrix.submatrix_one_equiv, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one, smul_smul,
    mul_comm]

/-- An inactive root remains an identity on the selected output after tracing
its unselected virtual legs. -/
theorem selectedRootBath_inactive (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hinactive : x ∉ U)
    (K : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ) :
    bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U)) K =
      ((Fintype.card (c.RootTracedEdge x → Fin D) : ℂ) * K.trace) •
        (1 : Matrix (c.RootSelectedEdge x → Fin D) (c.RootSelectedEdge x → Fin D) ℂ) := by
  classical
  have hl := bathChannel_output_partialTrace (c.rootChannelRows x hx A U) K
    (c.splitRootSelection x).symm
  change _ = bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U)) K at hl
  rw [← hl, c.bathChannel_inactiveRoot x hx A U hinactive]
  exact scalar_identity_marginal (c.splitRootSelection x).symm K.trace

/-- The inactive selected output has an independent identity factor on the retained root legs. -/
theorem selectedState_inactive_factor (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hinactive : x ∉ U)
    (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    ∃ B : Matrix (c.OtherSelectedEdge x → Fin D) (c.OtherSelectedEdge x → Fin D) ℂ,
      (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm
        (c.splitSelectedFrontier x).symm =
        (1 : Matrix (c.RootSelectedEdge x → Fin D) (c.RootSelectedEdge x → Fin D) ℂ) ⊗ₖ B := by
  classical
  let T := ((c.fullDeletion x).selectedState A U).submatrix (c.splitDeletionSelected x hx).symm
    (c.splitDeletionSelected x hx).symm
  let R := Matrix.tensorMapId (bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U))) T
  let coeff : ℂ := Fintype.card (c.RootTracedEdge x → Fin D)
  let I := (1 : Matrix (c.RootSelectedEdge x → Fin D) (c.RootSelectedEdge x → Fin D) ℂ)
  have hcore : R = coeff • (I ⊗ₖ Matrix.partialTraceLeft T) := by
    ext ⟨a, s⟩ ⟨b, t⟩
    change Matrix.tensorMapId _ T (a, s) (b, t) = _
    rw [Matrix.tensorMapId_apply, selectedRootBath_inactive c x hx A U hinactive]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply]
    have htr : (Matrix.bipartiteSlice T s t).trace = Matrix.partialTraceLeft T s t := rfl
    rw [htr]
    ring
  use (R.trace⁻¹ * coeff) • Matrix.partialTraceLeft T
  have hnorm := c.selectedState_eq_bathChannel x hx A U hchild
  change _ = R.trace⁻¹ • R at hnorm
  calc
    _ = R.trace⁻¹ • R := hnorm
    _ = R.trace⁻¹ • (coeff • (I ⊗ₖ Matrix.partialTraceLeft T)) := by rw [← hcore]
    _ = _ := by rw [Matrix.kronecker_smul, smul_smul]

/-- An inactive selected root kills every traceless root observable, with
arbitrary spectator observable. -/
theorem selectedState_inactive_pairing_zero (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hinactive : x ∉ U)
    (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (H : Matrix (c.RootSelectedEdge x → Fin D) (c.RootSelectedEdge x → Fin D) ℂ)
    (J : Matrix (c.OtherSelectedEdge x → Fin D) (c.OtherSelectedEdge x → Fin D) ℂ)
    (hH : H.trace = 0) :
    (((c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm
      (c.splitSelectedFrontier x).symm) * (H ⊗ₖ J)).trace = 0 := by
  obtain ⟨B, hB⟩ := c.selectedState_inactive_factor x hx A U hinactive hchild
  rw [hB, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, hH, zero_mul]


end

end PEPSProofs.FrontierFive.Cut
