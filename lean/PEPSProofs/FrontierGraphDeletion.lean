import PEPSProofs.FrontierGraphCut

/-! Splitting the finite contraction at a newly deleted site. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped Matrix BigOperators ComplexConjugate

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev AtVertex (x : V) (e : Edge G) : Prop :=
  e.val.1 = x ∨ e.val.2 = x

/-- Internal bonds from the root to a surviving neighbor become exposed on deletion. -/
abbrev FreshEdge (c : Cut G) (x : V) := {e : c.InternalEdge // AtVertex x e.val}

instance (c : Cut G) (x : V) : Fintype (c.FreshEdge x) :=
  Subtype.fintype fun e : c.InternalEdge ↦ AtVertex x e.val

omit [Fintype V] [DecidableRel G.Adj] in
theorem internal_after_insert (c d : Cut G) (x : V)
    (hd : d.removed = insert x c.removed) (e : Edge G) :
    d.IsInternal e ↔ c.IsInternal e ∧ ¬ AtVertex x e := by
  simp only [IsInternal, AtVertex, hd, Finset.mem_insert, not_or]
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
theorem boundary_after_insert (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (e : Edge G) :
    d.IsBoundary e ↔ (c.IsBoundary e ∧ ¬ AtVertex x e) ∨
      (c.IsInternal e ∧ AtVertex x e) := by
  have hne := ne_of_lt e.property.1
  by_cases h₁ : e.val.1 = x
  · have h₂ : e.val.2 ≠ x := fun h₂ ↦ hne (h₁.trans h₂.symm)
    simp [IsBoundary, IsInternal, AtVertex, hd, h₁, h₂, hx]
  · by_cases h₂ : e.val.2 = x
    · simp [IsBoundary, IsInternal, AtVertex, hd, h₁, h₂, hx]
    · simp [IsBoundary, IsInternal, AtVertex, hd, h₁, h₂]

private def retainedInternalEquiv (c d : Cut G) (x : V)
    (hd : d.removed = insert x c.removed) :
    {e : c.InternalEdge // ¬ AtVertex x e.val} ≃ d.InternalEdge where
  toFun e := ⟨e.val.val, (internal_after_insert c d x hd e.val.val).2 ⟨e.val.property, e.property⟩⟩
  invFun e := ⟨⟨e.val, ((internal_after_insert c d x hd e.val).1 e.property).1⟩,
    ((internal_after_insert c d x hd e.val).1 e.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex parent internal configurations by the new exposed edges followed by
the child internal configurations. -/
def splitInternal (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed) :
    (c.InternalEdge → Fin D) ≃ (c.FreshEdge x → Fin D) × (d.InternalEdge → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun e : c.InternalEdge ↦ AtVertex x e.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (c.retainedInternalEquiv d x hd) (Equiv.refl _)))

/-- The child boundary receives the surviving old labels and the freshly exposed labels. -/
def childBoundary (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (b : c.BoundaryEdge → Fin D)
    (f : c.FreshEdge x → Fin D) : d.BoundaryEdge → Fin D := fun e ↦
  if h : AtVertex x e.val then
    f ⟨⟨e.val, ((boundary_after_insert c d x hx hd e.val).1 e.property).resolve_left
      (fun ho ↦ ho.2 h) |>.1⟩, h⟩
  else
    b ⟨e.val, ((boundary_after_insert c d x hx hd e.val).1 e.property).resolve_right
      (fun hn ↦ h hn.2) |>.1⟩

private def remainingOfInsert (c d : Cut G) (x : V) (hd : d.removed = insert x c.removed)
    (w : d.Remaining) : c.Remaining :=
  ⟨w.val, fun hw ↦ w.property ((congrArg (fun H : Finset V ↦ w.val ∈ H) hd).mpr (Finset.mem_insert_of_mem hw))⟩

/-- The local root label uses both its fresh labels and all its old exposed legs. -/
def rootLabels (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (b : c.BoundaryEdge → Fin D) (f : c.FreshEdge x → Fin D) : SiteIndex G D x :=
  fun e ↦ if h : c.IsInternal e.val then f ⟨⟨e.val, h⟩, e.property⟩
    else b ⟨e.val, c.boundary_of_not_internal ⟨x, hx⟩ e h⟩

omit [Fintype V] in
theorem cutAtSite_root (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (b : c.BoundaryEdge → Fin D)
    (η : c.InternalEdge → Fin D) :
    c.cutAtSite ⟨x, hx⟩ η b = c.rootLabels x hx b (c.splitInternal d x hd η).1 := by
  funext e
  simp only [rootLabels, cutAtSite]
  split
  · simp [splitInternal, Equiv.piEquivPiSubtypeProd]
  · rfl

omit [Fintype V] in
theorem cutAtSite_child (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (b : c.BoundaryEdge → Fin D)
    (η : c.InternalEdge → Fin D) (w : d.Remaining) :
    c.cutAtSite (c.remainingOfInsert d x hd w) η b =
      d.cutAtSite w (c.splitInternal d x hd η).2
        (c.childBoundary d x hx hd b (c.splitInternal d x hd η).1) := by
  funext e
  by_cases hi : d.IsInternal e.val
  · obtain ⟨hp, _⟩ := (internal_after_insert c d x hd e.val).1 hi
    simp only [cutAtSite, dite_eq_left hp, dite_eq_left hi, splitInternal, retainedInternalEquiv,
      Equiv.piEquivPiSubtypeProd]
    rfl
  · by_cases hp : c.IsInternal e.val
    · have ha : AtVertex x e.val := by
        by_contra hb
        exact hi ((internal_after_insert c d x hd e.val).2 ⟨hp, hb⟩)
      simp only [cutAtSite, dite_eq_right hi, dite_eq_left hp, childBoundary, dite_eq_left ha,
        splitInternal, Equiv.piEquivPiSubtypeProd]
      rfl
    · have ha : ¬ AtVertex x e.val := by
        intro ha
        have hw : w.val ∉ insert x c.removed :=
          (congrArg (fun H : Finset V ↦ w.val ∉ H) hd).mp w.property
        rw [Finset.mem_insert, not_or] at hw
        rcases e.property with hleft | hright
        · rcases ha with hl | hr
          · exact hw.1 (hleft.symm.trans hl)
          · exact hp ⟨hleft.symm ▸ hw.2, hr.symm ▸ hx⟩
        · rcases ha with hl | hr
          · exact hp ⟨hl.symm ▸ hx, hright.symm ▸ hw.2⟩
          · exact hw.1 (hright.symm.trans hr)
      simp only [cutAtSite, dite_eq_right hi, dite_eq_right hp, childBoundary, dite_eq_right ha]

private def remainingInsertEquiv (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) :
    d.Remaining ≃ {w : c.Remaining // w ≠ ⟨x, hx⟩} where
  toFun w := ⟨c.remainingOfInsert d x hd w, fun hw ↦
    w.property ((congrArg (fun H : Finset V ↦ w.val ∈ H) hd).mpr
      (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hw))))⟩
  invFun w := ⟨w.val.val, (congrArg (fun H : Finset V ↦ w.val.val ∉ H) hd).mpr <|
    by simpa only [Finset.mem_insert, not_or] using
      And.intro (fun he ↦ w.property (Subtype.ext he)) w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableRel G.Adj] in
private theorem prod_remaining_insert (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (f : c.Remaining → ℂ) :
    (∏ w, f w) = f ⟨x, hx⟩ * ∏ w : d.Remaining, f (c.remainingOfInsert d x hd w) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ⟨x, hx⟩)]
  congr 1
  rw [Finset.prod_subtype (p := fun w : c.Remaining ↦ w ≠ ⟨x, hx⟩) _ (fun w ↦ by simp)]
  exact ((c.remainingInsertEquiv d x hx hd).prod_comp fun w ↦ f w.val).symm

/-- Insert a root operator into an arbitrary child kernel. The child boundary
contains the fresh root inputs and the old boundary legs away from the root. -/
def glueKernel (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (M : Matrix (SiteIndex G D x) (SiteIndex G D x) ℂ)
    (K : Matrix (d.BoundaryEdge → Fin D) (d.BoundaryEdge → Fin D) ℂ) :
    Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ :=
  Matrix.of fun b b' ↦ ∑ ket : c.FreshEdge x → Fin D, ∑ bra : c.FreshEdge x → Fin D,
    M (c.rootLabels x hx b' ket) (c.rootLabels x hx b bra) *
      K (c.childBoundary d x hx hd b bra) (c.childBoundary d x hx hd b' ket)

/-- The exact finite cut contraction when inserting a previously deleted root. -/
theorem cutGram_glue (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (A : SiteRows G D p) (U : Finset V) :
    c.cutGram A U = c.glueKernel d x hx hd (activityOperators A U x) (d.cutGram A U) := by
  let : Fintype ((c.FreshEdge x → Fin D) × (d.InternalEdge → Fin D)) := instFintypeProd _ _
  let e := (c.splitInternal (D := D) d x hd).symm
  have hsum (f : (c.InternalEdge → Fin D) → ℂ) :
      (∑ η, f η) = ∑ z, f (e z) := (e.sum_comp f).symm
  ext b b'
  rw [c.cutGram_apply, hsum]
  simp_rw [hsum, Fintype.sum_prod_type, c.prod_remaining_insert d x hx hd,
    c.cutAtSite_root d x hx hd, c.cutAtSite_child d x hx hd]
  change (∑ ket, ∑ ki, ∑ bra, ∑ bi,
      activityOperators A U x
        (c.rootLabels x hx b' ((c.splitInternal d x hd) (e (ket, ki))).1)
        (c.rootLabels x hx b ((c.splitInternal d x hd) (e (bra, bi))).1) * _) = _
  simp only [e, Equiv.apply_symm_apply, glueKernel, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ket _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bra _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  rw [d.cutGram_apply]
  rfl

theorem glueKernel_smul (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (M : Matrix (SiteIndex G D x) (SiteIndex G D x) ℂ)
    (K : Matrix (d.BoundaryEdge → Fin D) (d.BoundaryEdge → Fin D) ℂ) (α : ℂ) :
    c.glueKernel d x hx hd M (α • K) = α • c.glueKernel d x hx hd M K := by
  ext b b'
  simp only [glueKernel, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
  ring

/-- Inserting the local root operator into the normalized child and normalizing
its output is exactly the parent's normalized cut state. -/
theorem cutState_glue (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (A : SiteRows G D p) (U : Finset V)
    (hchild : (d.cutGram A U).trace ≠ 0) :
    let Z := c.glueKernel d x hx hd (activityOperators A U x) (d.cutState A U)
    c.cutState A U = Z.trace⁻¹ • Z := by
  dsimp only
  rw [cutState, cutState, glueKernel_smul, ← cutGram_glue, Matrix.trace_smul, smul_eq_mul,
    mul_inv_rev, smul_smul, inv_inv, mul_assoc, mul_inv_cancel₀ hchild, mul_one]

end

end PEPSProofs.FrontierFive.Cut
