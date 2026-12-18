import PEPSProofs.FrontierHaarGraphProduct

/-! Moving an untouched input leg into an augmented row register. -/

open TNLean.PEPS (IncidentEdge)
open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {O I F : Type*} [Fintype O] [Fintype F] [DecidableEq F]

/-- A row rotation on the original augmented register acts as the identity on
an additional leg when that leg is reclassified from input to output. -/
theorem rotation_preserves_moved_input (W : Matrix O O ℂ) (A : O → F × I → ℂ)
    (a : O) (f : F) (i : I) :
    (∑ r : O, conj (W a r) * A r (f, i)) =
      ∑ z : O × F, conj ((W ⊗ₖ (1 : Matrix F F ℂ)) (a, f) z) * A z.1 (z.2, i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_one, mul_zero,
    apply_ite, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single f]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- Tracing an isometrically rotated spectator register preserves the marginal
on input legs that do not participate in the rotation. -/
theorem fresh_marginal_invariant {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq α] (U : Matrix β β ℂ) (hU : Uᴴ * U = 1) (T : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceRight
      (((1 : Matrix α α ℂ) ⊗ₖ U) * T * ((1 : Matrix α α ℂ) ⊗ₖ U)ᴴ) =
      Matrix.partialTraceRight T := by
  classical
  rw [Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ hU,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

section CutGeometry

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- A surviving child site is also present before the deletion. -/
def beforeDeletion (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed)
    (w : d.Remaining) : c.Remaining :=
  ⟨w.val, fun h ↦ w.property ((congrArg (fun H : Finset V ↦ w.val ∈ H) hd).mpr
    (Finset.mem_insert_of_mem h))⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem remaining_ne_root (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed)
    (w : d.Remaining) : w.val ≠ x := by
  intro h
  exact w.property ((congrArg (fun H : Finset V ↦ w.val ∈ H) hd).mpr
    (Finset.mem_insert.mpr (Or.inl h)))

/-- Fresh inputs at one surviving neighbor are exactly its previously
contracted edges touching the deleted root. -/
abbrev MovedAt (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed) (w : d.Remaining) :=
  {e : c.ContractedAt (c.beforeDeletion d x hd w) // AtVertex x e.val.val}

instance (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    Fintype (c.MovedAt d x hd w) := by
  classical
  exact Subtype.fintype (fun e : c.ContractedAt (c.beforeDeletion d x hd w) ↦ AtVertex x e.val.val)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem oldExposed_not_root (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining)
    (e : c.ExposedAt (c.beforeDeletion d x hd w)) : ¬ AtVertex x e.val.val := by
  intro he
  have hroot := c.exposedEndpoint_eq_of_incident ⟨x, hx⟩ e.val he
  have hboth := congrArg (fun v : c.Remaining ↦ v.val) (e.property.symm.trans hroot)
  exact remaining_ne_root c d x hd w hboth

omit [Fintype V] [DecidableRel G.Adj] in
private theorem childExposed_incident (d : Cut G) (w : d.Remaining) (e : d.ExposedAt w) :
    AtVertex w.val e.val.val :=
  (congrArg (fun q : d.Remaining ↦ AtVertex q.val e.val.val) e.property).mp
    (d.exposedEndpoint_incident e.val)

private def childExposedOldEquiv (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    {e : d.ExposedAt w // ¬ AtVertex x e.val.val} ≃ c.ExposedAt (c.beforeDeletion d x hd w) where
  toFun e :=
    let b : c.BoundaryEdge := ⟨e.val.val.val, ((boundary_after_insert c d x hx hd e.val.val.val).1
      e.val.val.property).resolve_right (fun hr ↦ e.property hr.2) |>.1⟩
    ⟨b, c.exposedEndpoint_eq_of_incident (c.beforeDeletion d x hd w) b (childExposed_incident d w e.val)⟩
  invFun e :=
    let h := c.oldExposed_not_root d x hx hd w e
    let b : d.BoundaryEdge := ⟨e.val.val, (boundary_after_insert c d x hx hd e.val.val).2
      (Or.inl ⟨e.val.property, h⟩)⟩
    let he := (congrArg (fun q : c.Remaining ↦ AtVertex q.val e.val.val) e.property).mp
      (c.exposedEndpoint_incident e.val)
    ⟨⟨b, d.exposedEndpoint_eq_of_incident w b he⟩, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def childExposedMovedEquiv (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    {e : d.ExposedAt w // AtVertex x e.val.val} ≃ c.MovedAt d x hd w where
  toFun e :=
    let hW := childExposed_incident d w e.val
    let hI := (((boundary_after_insert c d x hx hd e.val.val.val).1 e.val.val.property).resolve_left
      (fun hl ↦ hl.2 e.property)).1
    ⟨⟨⟨e.val.val.val, hW⟩, hI⟩, e.property⟩
  invFun e :=
    let b : d.BoundaryEdge := ⟨e.val.val.val,
      (boundary_after_insert c d x hx hd e.val.val.val).2 (Or.inr ⟨e.val.property, e.property⟩)⟩
    ⟨⟨b, d.exposedEndpoint_eq_of_incident w b e.val.val.property⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def childContractedEquiv (c d : Cut G) (x : V)
    (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    {e : c.ContractedAt (c.beforeDeletion d x hd w) // ¬ AtVertex x e.val.val} ≃ d.ContractedAt w where
  toFun e := ⟨e.val.val, (internal_after_insert c d x hd e.val.val.val).2 ⟨e.val.property, e.property⟩⟩
  invFun e :=
    let h := (internal_after_insert c d x hd e.val.val).1 e.property
    ⟨⟨e.val, h.1⟩, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At a child spectator, the augmented row splits into the original augmented
row and only the new fresh input labels. -/
def spectatorChildRows (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    d.EndpointRows w D p ≃
      c.EndpointRows (c.beforeDeletion d x hd w) D p × (c.MovedAt d x hd w → Fin D) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.piEquivPiSubtypeProd
      (fun e : d.ExposedAt w ↦ ¬ AtVertex x e.val.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (c.childExposedOldEquiv d x hx hd w) (Equiv.refl _))
      (Equiv.arrowCongr
        ((Equiv.subtypeEquivRight fun _ ↦ not_not).trans (c.childExposedMovedEquiv d x hx hd w))
        (Equiv.refl _))))).trans (Equiv.prodAssoc _ _ _).symm

/-- Before deletion those same newly exposed labels were part of the
spectator's contracted input register. -/
def spectatorParentInputs (c d : Cut G) (x : V)
    (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    c.EndpointColumns (c.beforeDeletion d x hd w) D ≃ (c.MovedAt d x hd w → Fin D) ×
      d.EndpointColumns w D :=
  (Equiv.piEquivPiSubtypeProd (fun e : c.ContractedAt (c.beforeDeletion d x hd w) ↦
    AtVertex x e.val.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (c.childContractedEquiv d x hd w) (Equiv.refl _)))


omit [Fintype V] in
/-- The two local matrix layouts use the same native indices. The moved labels
are the last outputs of the child and the first inputs of the parent. -/
theorem spectatorEndpoint_coordinates (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining) (q : Fin p × SiteIndex G D w.val) :
    let before := c.endpointMatrixIndex (c.beforeDeletion d x hd w) q
    let after := d.endpointMatrixIndex w q
    let oldInput := c.spectatorParentInputs d x hd w before.2
    (c.spectatorChildRows d x hx hd w after.1, after.2) =
      ((before.1, oldInput.1), oldInput.2) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · rfl
  · rfl

private instance (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    Fintype (c.MovedAt d x hd w → Fin D) := by
  classical
  exact Pi.instFintype

/-- Lift a parent-side row matrix to the child by putting an identity on all
fresh inputs that are now exposed at that endpoint. -/
def spectatorLift (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining)
    (W : Matrix (c.EndpointRows (c.beforeDeletion d x hd w) D p)
      (c.EndpointRows (c.beforeDeletion d x hd w) D p) ℂ) :
    Matrix (d.EndpointRows w D p) (d.EndpointRows w D p) ℂ := by
  classical
  let e := c.spectatorChildRows (D := D) (p := p) d x hx hd w
  exact (W ⊗ₖ (1 : Matrix (c.MovedAt d x hd w → Fin D) (c.MovedAt d x hd w → Fin D) ℂ)).submatrix e e

set_option maxHeartbeats 650000 in
/-- Inserting the identity on the moved legs preserves the update of the
native tensor rows. -/
theorem rotatedEndpointRows_spectatorLift (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining)
    (W : Matrix (c.EndpointRows (c.beforeDeletion d x hd w) D p)
      (c.EndpointRows (c.beforeDeletion d x hd w) D p) ℂ) (A : SiteRows G D p) :
    c.rotatedEndpointRows (c.beforeDeletion d x hd w) W A =
      d.rotatedEndpointRows w (c.spectatorLift d x hx hd w W) A := by
  classical
  let ec := c.endpointMatrixIndex (D := D) (p := p) (c.beforeDeletion d x hd w)
  let ed := d.endpointMatrixIndex (D := D) (p := p) w
  let eo := c.spectatorChildRows (D := D) (p := p) d x hx hd w
  let ei := c.spectatorParentInputs (D := D) d x hd w
  let Q := W ⊗ₖ (1 : Matrix (c.MovedAt d x hd w → Fin D) (c.MovedAt d x hd w → Fin D) ℂ)
  have hcoord (q : Fin p × SiteIndex G D w.val) :
      (eo (ed q).1, (ed q).2) = (((ec q).1, (ei (ec q).2).1), (ei (ec q).2).2) :=
    c.spectatorEndpoint_coordinates d x hx hd w q
  have hBack (r : c.EndpointRows (c.beforeDeletion d x hd w) D p × (c.MovedAt d x hd w → Fin D))
      (i : d.EndpointColumns w D) :
      ed.symm (eo.symm r, i) = ec.symm (r.1, ei.symm (r.2, i)) := by
    let q := ec.symm (r.1, ei.symm (r.2, i))
    have h := hcoord q
    simp only [q, Equiv.apply_symm_apply] at h
    have hs := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    apply ed.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (eo.injective (by rw [Equiv.apply_symm_apply]; exact hs.symm)) ht.symm
  unfold rotatedEndpointRows
  change Function.update A w.val _ = Function.update A w.val _
  congr 1
  funext s j
  let in₀ := ei (ec (s, j)).2
  let localEntry (r : c.EndpointRows (c.beforeDeletion d x hd w) D p)
      (i : (c.MovedAt d x hd w → Fin D) × d.EndpointColumns w D) :=
    let q := ec.symm (r, ei.symm i)
    A w.val q.1 q.2
  have hRot := rotation_preserves_moved_input W localEntry (ec (s, j)).1 in₀.1 in₀.2
  have hEq := hcoord (s, j)
  have hRow := congrArg Prod.fst hEq
  have hInput := congrArg Prod.snd hEq
  change (∑ r, conj (W (ec (s, j)).1 r) * A w.val (ec.symm (r, (ec (s, j)).2)).1
    (ec.symm (r, (ec (s, j)).2)).2) =
      ∑ t, conj (Q (eo (ed (s, j)).1) (eo t)) * A w.val
        (ed.symm (t, (ed (s, j)).2)).1 (ed.symm (t, (ed (s, j)).2)).2
  rw [← eo.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, hBack]
  change eo (ed (s, j)).1 = ((ec (s, j)).1, in₀.1) at hRow
  change (ed (s, j)).2 = in₀.2 at hInput
  rw [hRow, hInput]
  have hOld : ei.symm (in₀.1, in₀.2) = (ec (s, j)).2 := ei.symm_apply_apply _
  simpa only [localEntry, hOld] using hRot


private instance (c : Cut G) (v : c.Remaining) (D p : ℕ) : DecidableEq (c.EndpointRows v D p) :=
  Classical.decEq _

private instance (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed) (w : d.Remaining) :
    DecidableEq (c.MovedAt d x hd w → Fin D) :=
  Classical.decEq _

private instance (d : Cut G) (S : Finset V) (w : d.AugmentedSite S) :
    DecidableEq (d.OtherGroupedLabels S w D p) :=
  Classical.decEq _

private def reindexUnitaryLift {O F K : Type*} [Fintype O] [Fintype F] [Fintype K]
    [DecidableEq O] [DecidableEq F] [DecidableEq K]
    (W : Matrix.unitaryGroup O ℂ) (e : K ≃ O × F) : Matrix.unitaryGroup K ℂ :=
  ⟨((W : Matrix O O ℂ) ⊗ₖ (1 : Matrix F F ℂ)).submatrix e e,
    Matrix.submatrix_equiv_mem_unitary.mpr
      (Matrix.kronecker_mem_unitary W.property (show (1 : Matrix F F ℂ) ∈ Matrix.unitaryGroup F ℂ from one_mem _))⟩

/-- The extra child identity factor preserves unitarity. -/
def spectatorLiftUnitary (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining)
    [DecidableEq (c.EndpointRows (c.beforeDeletion d x hd w) D p)]
    (W : Matrix.unitaryGroup (c.EndpointRows (c.beforeDeletion d x hd w) D p) ℂ) :
    Matrix.unitaryGroup (d.EndpointRows w D p) ℂ :=
  reindexUnitaryLift W (c.spectatorChildRows d x hx hd w)

theorem spectatorLiftUnitary_val (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (w : d.Remaining)
    [DecidableEq (c.EndpointRows (c.beforeDeletion d x hd w) D p)]
    (W : Matrix.unitaryGroup (c.EndpointRows (c.beforeDeletion d x hd w) D p) ℂ) :
    (c.spectatorLiftUnitary d x hx hd w W).val = c.spectatorLift d x hx hd w W.val := by
  ext i j
  let e := c.spectatorChildRows (D := D) (p := p) d x hx hd w
  dsimp only [spectatorLiftUnitary, reindexUnitaryLift, spectatorLift]
  simp only [Matrix.submatrix_apply]
  by_cases h : (e i).2 = (e j).2 <;> simp [Matrix.one_apply, e, h]

end CutGeometry

end

end PEPSProofs.FrontierFive.Cut
