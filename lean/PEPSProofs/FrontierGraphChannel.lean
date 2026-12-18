import PEPSProofs.FrontierGraphDeletion
import QICLean.Channel.TensorMap
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The bath-traced local channel for deletion at a cut. -/

open ManyBody (Edge)
open scoped Matrix BigOperators ComplexConjugate Kronecker

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem boundary_split_after_insert (c d : Cut G) (x : V) (hx : x ∉ c.removed)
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

/-- Exposed parent legs at the root, and exposed parent legs at the other sites. -/
abbrev RootOpenEdge (c : Cut G) (x : V) := {e : c.BoundaryEdge // AtVertex x e.val}
abbrev OtherOpenEdge (c : Cut G) (x : V) := {e : c.BoundaryEdge // ¬ AtVertex x e.val}

instance (c : Cut G) (x : V) : Fintype (c.RootOpenEdge x) :=
  Subtype.fintype fun e : c.BoundaryEdge ↦ AtVertex x e.val

instance (c : Cut G) (x : V) : Fintype (c.OtherOpenEdge x) :=
  Subtype.fintype fun e : c.BoundaryEdge ↦ ¬ AtVertex x e.val

instance (c : Cut G) (x : V) :
    Fintype ((c.RootOpenEdge x → Fin D) × (c.OtherOpenEdge x → Fin D)) :=
  instFintypeProd _ _

/-- Coordinates on the parent boundary split off the exposed legs of the root. -/
def splitParentBoundary (c : Cut G) (x : V) :
    (c.BoundaryEdge → Fin D) ≃ (c.RootOpenEdge x → Fin D) × (c.OtherOpenEdge x → Fin D) :=
  Equiv.piEquivPiSubtypeProd (fun e : c.BoundaryEdge ↦ AtVertex x e.val) fun _ ↦ Fin D

private def childFreshEquiv (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) :
    {e : d.BoundaryEdge // AtVertex x e.val} ≃ c.FreshEdge x where
  toFun e := ⟨⟨e.val.val,
    ((boundary_split_after_insert c d x hx hd e.val.val).1 e.val.property).resolve_left
      (fun ho ↦ ho.2 e.property) |>.1⟩, e.property⟩
  invFun e := ⟨⟨e.val.val, (boundary_split_after_insert c d x hx hd e.val.val).2
    (Or.inr ⟨e.val.property, e.property⟩)⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def childOtherEquiv (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) :
    {e : d.BoundaryEdge // ¬ AtVertex x e.val} ≃ c.OtherOpenEdge x where
  toFun e := ⟨⟨e.val.val,
    ((boundary_split_after_insert c d x hx hd e.val.val).1 e.val.property).resolve_right
      (fun hn ↦ e.property hn.2) |>.1⟩, e.property⟩
  invFun e := ⟨⟨e.val.val, (boundary_split_after_insert c d x hx hd e.val.val).2
    (Or.inl ⟨e.val.property, e.property⟩)⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The child boundary splits into fresh inputs and exactly the same exterior
spectator labels as the parent. -/
def splitChildBoundary (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) :
    (d.BoundaryEdge → Fin D) ≃ (c.FreshEdge x → Fin D) × (c.OtherOpenEdge x → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun e : d.BoundaryEdge ↦ AtVertex x e.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (c.childFreshEquiv d x hx hd) (Equiv.refl _))
      (Equiv.arrowCongr (c.childOtherEquiv d x hx hd) (Equiv.refl _)))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem childBoundary_eq_splitChild (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (b : c.BoundaryEdge → Fin D)
    (f : c.FreshEdge x → Fin D) :
    c.childBoundary d x hx hd b f =
      (c.splitChildBoundary d x hx hd).symm (f, (c.splitParentBoundary x b).2) := by
  ext e
  unfold splitChildBoundary
  rw [Equiv.symm_trans_apply, Equiv.piEquivPiSubtypeProd_symm_apply]
  unfold childBoundary
  split <;> rfl

/-- The root's local labels depend only on its fresh legs and its exposed parent legs. -/
def rootLocalLabels (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (b : c.RootOpenEdge x → Fin D) (f : c.FreshEdge x → Fin D) : SiteIndex G D x :=
  fun e ↦ if h : c.IsInternal e.val then f ⟨⟨e.val, h⟩, e.property⟩
    else b ⟨⟨e.val, c.boundary_of_not_internal ⟨x, hx⟩ e h⟩, e.property⟩

omit [Fintype V] in
private theorem rootLabels_eq_local (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (b : c.BoundaryEdge → Fin D) (f : c.FreshEdge x → Fin D) :
    c.rootLabels x hx b f = c.rootLocalLabels x hx (c.splitParentBoundary x b).1 f := rfl

section LocalChannel

variable {I O B : Type*} [Fintype I] [Fintype B]

/-- The local matrix channel with the final row coordinate treated as a bath. -/
def bathChannel (L : Matrix (O × B) I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ :=
  Matrix.partialTraceRightLM.comp
    ((mulRightLinearMap (O × B) ℂ Lᴴ).comp (mulLeftLinearMap I ℂ L))

theorem bathChannel_apply (L : Matrix (O × B) I ℂ) (K : Matrix I I ℂ) (a b : O) :
    bathChannel L K a b =
      ∑ s : B, ∑ j : I, ∑ i : I, L (a, s) i * K i j * conj (L (b, s) j) := by
  change Matrix.partialTraceRight (L * K * Lᴴ) a b = _
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Finset.sum_mul]

end LocalChannel

/-- Root rows with the conjugation required by the cavity-kernel convention. -/
def rootChannelRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    Matrix ((c.RootOpenEdge x → Fin D) × (Fin p ⊕ SiteIndex G D x))
      (c.FreshEdge x → Fin D) ℂ :=
  Matrix.of fun u i ↦ conj (partialAmplitude A U x u.2 (c.rootLocalLabels x hx u.1 i))

private theorem glueKernel_reindex_entry (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed)
    (M : Matrix (SiteIndex G D x) (SiteIndex G D x) ℂ)
    (K : Matrix (d.BoundaryEdge → Fin D) (d.BoundaryEdge → Fin D) ℂ)
    (a b : (c.RootOpenEdge x → Fin D) × (c.OtherOpenEdge x → Fin D)) :
    c.glueKernel d x hx hd M K ((c.splitParentBoundary x).symm a)
        ((c.splitParentBoundary x).symm b) =
      ∑ j : c.FreshEdge x → Fin D, ∑ i : c.FreshEdge x → Fin D,
        M (c.rootLocalLabels x hx b.1 j) (c.rootLocalLabels x hx a.1 i) *
          K ((c.splitChildBoundary d x hx hd).symm (i, a.2))
            ((c.splitChildBoundary d x hx hd).symm (j, b.2)) := by
  simp only [glueKernel, Matrix.of_apply, rootLabels_eq_local,
    childBoundary_eq_splitChild, Equiv.apply_symm_apply]

private theorem bathChannel_root_apply (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (K : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ)
    (a b : c.RootOpenEdge x → Fin D) :
    bathChannel (c.rootChannelRows x hx A U) K a b =
      ∑ j : c.FreshEdge x → Fin D, ∑ i : c.FreshEdge x → Fin D,
        activityOperators A U x (c.rootLocalLabels x hx b j) (c.rootLocalLabels x hx a i) * K i j := by
  simp only [bathChannel_apply, rootChannelRows, Matrix.of_apply, starRingEnd_self_apply]
  have h (i j : c.FreshEdge x → Fin D) := partialAmplitude_gram A U x
    (c.rootLocalLabels x hx b j) (c.rootLocalLabels x hx a i)
  simp_rw [← h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The exact gluing map is the bath-traced root channel tensored with the
identity on all surviving exterior legs. -/
theorem glueKernel_eq_bathChannel (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (A : SiteRows G D p) (U : Finset V)
    (K : Matrix (d.BoundaryEdge → Fin D) (d.BoundaryEdge → Fin D) ℂ) :
    (c.glueKernel d x hx hd (activityOperators A U x) K).submatrix
        (c.splitParentBoundary x).symm (c.splitParentBoundary x).symm =
      Matrix.tensorMapId (bathChannel (c.rootChannelRows x hx A U))
        (K.submatrix (c.splitChildBoundary d x hx hd).symm (c.splitChildBoundary d x hx hd).symm) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [Matrix.submatrix_apply, glueKernel_reindex_entry, Matrix.tensorMapId_apply, bathChannel_root_apply]
  rfl


/-- The normalized child state produces the normalized parent state by the
same bath-traced channel, with a single trace normalization. -/
theorem cutState_eq_bathChannel (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (A : SiteRows G D p) (U : Finset V)
    (hchild : (d.cutGram A U).trace ≠ 0) :
    let Z := Matrix.tensorMapId (bathChannel (c.rootChannelRows x hx A U))
      ((d.cutState A U).submatrix (c.splitChildBoundary d x hx hd).symm
        (c.splitChildBoundary d x hx hd).symm)
    (c.cutState A U).submatrix (c.splitParentBoundary x).symm (c.splitParentBoundary x).symm =
      Z.trace⁻¹ • Z := by
  dsimp only
  have hz := c.glueKernel_eq_bathChannel d x hx hd A U (d.cutState A U)
  let Z := c.glueKernel d x hx hd (activityOperators A U x) (d.cutState A U)
  have htrace := Matrix.trace_submatrix_equiv (c.splitParentBoundary x).symm Z
  rw [c.cutState_glue d x hx hd A U hchild, ← hz, htrace]
  rfl

/-- At an active site the bath only has the physical row index. -/
def activeRootChannelRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) :
    Matrix ((c.RootOpenEdge x → Fin D) × Fin p) (c.FreshEdge x → Fin D) ℂ :=
  Matrix.of fun u i ↦ (↑(Real.sqrt p) : ℂ)⁻¹ * conj (A x u.2 (c.rootLocalLabels x hx u.1 i))

/-- The auxiliary inactive alphabet contributes exactly zero when the root is active. -/
theorem bathChannel_activeRoot (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hactive : x ∈ U) :
    bathChannel (c.rootChannelRows x hx A U) = bathChannel (c.activeRootChannelRows x hx A) := by
  ext K a b
  rw [bathChannel_apply, bathChannel_apply, Fintype.sum_sum_type]
  simp only [rootChannelRows, activeRootChannelRows, Matrix.of_apply, partialAmplitude, hactive,
    ite_true, map_mul, map_inv₀, Complex.conj_ofReal, map_zero, zero_mul, Finset.sum_const_zero, add_zero]

omit [Fintype V] in
private theorem rootLocalLabels_eq_iff (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a b : c.RootOpenEdge x → Fin D) (i j : c.FreshEdge x → Fin D) :
    c.rootLocalLabels x hx a i = c.rootLocalLabels x hx b j ↔ a = b ∧ i = j := by
  constructor
  · intro h
    constructor
    · funext e
      have hnot : ¬ c.IsInternal e.val.val := by
        intro hi
        rcases e.val.property with he | he
        · exact hi.1 he.1
        · exact hi.2 he.2
      have he := congrFun h (⟨e.val.val, e.property⟩ : TNLean.PEPS.IncidentEdge G x)
      simpa only [rootLocalLabels, dite_eq_right hnot] using he
    · funext e
      have he := congrFun h (⟨e.val.val, e.property⟩ : TNLean.PEPS.IncidentEdge G x)
      simpa only [rootLocalLabels, dite_eq_left e.val.property] using he
  · rintro ⟨rfl, rfl⟩
    rfl

/-- An inactive root traces its fresh inputs and adds an independent identity
on its exposed output legs. -/
theorem bathChannel_inactiveRoot (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hinactive : x ∉ U)
    (K : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ) :
    bathChannel (c.rootChannelRows x hx A U) K = K.trace •
      (1 : Matrix (c.RootOpenEdge x → Fin D) (c.RootOpenEdge x → Fin D) ℂ) := by
  classical
  ext a b
  rw [bathChannel_root_apply]
  simp only [activityOperators, hinactive, ite_false, Matrix.one_apply, rootLocalLabels_eq_iff,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hab : b = a
  · subst b
    simp [Matrix.trace]
  · simp [hab, Ne.symm hab]

/-- On the full boundary an inactive root outputs the identity tensored with
the spectator marginal. -/
theorem tensorMapId_inactiveRoot {S : Type*} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hinactive : x ∉ U)
    (K : Matrix ((c.FreshEdge x → Fin D) × S) ((c.FreshEdge x → Fin D) × S) ℂ) :
    Matrix.tensorMapId (bathChannel (c.rootChannelRows x hx A U)) K =
      (1 : Matrix (c.RootOpenEdge x → Fin D) (c.RootOpenEdge x → Fin D) ℂ) ⊗ₖ
        Matrix.partialTraceLeft K := by
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [Matrix.tensorMapId_apply, bathChannel_inactiveRoot c x hx A U hinactive,
    Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply]
  rw [mul_comm]
  rfl

section FurtherBath

variable {I O B P C : Type*} [Fintype I] [Fintype B] [Fintype C]

/-- Moving a further output factor into the bath gives the same linear channel
as a second partial trace over that factor. -/
theorem bathChannel_output_partialTrace (L : Matrix (O × B) I ℂ) (K : Matrix I I ℂ)
    (e : P × C ≃ O) :
    Matrix.partialTraceRight ((bathChannel L K).submatrix e e) =
      bathChannel (L.submatrix (fun j : P × (C × B) ↦ (e (j.1, j.2.1), j.2.2)) id) K := by
  ext a b
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, bathChannel_apply, id_eq,
    Fintype.sum_prod_type]

omit [Fintype I] in
/-- A partial trace on spectator coordinates commutes with a channel on the
local coordinates. -/
theorem tensorMapId_partialTrace_spectator {S E : Type*} [Fintype E]
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ)
    (K : Matrix (I × (S × E)) (I × (S × E)) ℂ) :
    let eo := (Equiv.prodAssoc O S E)
    let ei := (Equiv.prodAssoc I S E)
    Matrix.partialTraceRight ((Matrix.tensorMapId T K).submatrix eo eo) =
      Matrix.tensorMapId T (Matrix.partialTraceRight (K.submatrix ei ei)) := by
  dsimp only
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.tensorMapId_apply]
  have hslice :
      (∑ e : E, Matrix.bipartiteSlice K (s, e) (t, e)) =
        Matrix.bipartiteSlice
          (Matrix.partialTraceRight
            (K.submatrix (Equiv.prodAssoc I S E) (Equiv.prodAssoc I S E))) s t := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.bipartiteSlice_apply, Matrix.partialTraceRight_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply]
  rw [← hslice, map_sum, Matrix.sum_apply]

/-- Separately tracing root and spectator coordinates leaves the deleted
root's channel on the retained root outputs and the identity on the retained
spectator outputs. The traced root coordinate joins the root's bath. -/
theorem tensorMapId_bathChannel_partialTrace {S E : Type*} [Fintype E]
    (L : Matrix (O × B) I ℂ) (K : Matrix (I × (S × E)) (I × (S × E)) ℂ)
    (e : P × C ≃ O) :
    let parentIndex (j : (P × S) × (C × E)) := (e (j.1.1, j.2.1), (j.1.2, j.2.2))
    let childIndex := Equiv.prodAssoc I S E
    let rows (j : P × (C × B)) := (e (j.1, j.2.1), j.2.2)
    Matrix.partialTraceRight ((Matrix.tensorMapId (bathChannel L) K).submatrix parentIndex parentIndex) =
      Matrix.tensorMapId (bathChannel (L.submatrix rows id))
        (Matrix.partialTraceRight (K.submatrix childIndex childIndex)) := by
  dsimp only
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.tensorMapId_apply, bathChannel_apply, Matrix.bipartiteSlice_apply, Fintype.sum_prod_type,
    id_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]

end FurtherBath


abbrev RootSelectedEdge (c : Cut G) (x : V) := {e : c.RootOpenEdge x // c.IsSelected e.val}
abbrev RootTracedEdge (c : Cut G) (x : V) := {e : c.RootOpenEdge x // ¬ c.IsSelected e.val}
abbrev OtherSelectedEdge (c : Cut G) (x : V) := {e : c.OtherOpenEdge x // c.IsSelected e.val}
abbrev OtherTracedEdge (c : Cut G) (x : V) := {e : c.OtherOpenEdge x // ¬ c.IsSelected e.val}

instance (c : Cut G) (x : V) : Fintype (c.RootSelectedEdge x) :=
  Subtype.fintype fun e : c.RootOpenEdge x ↦ c.IsSelected e.val
instance (c : Cut G) (x : V) : Fintype (c.RootTracedEdge x) :=
  Subtype.fintype fun e : c.RootOpenEdge x ↦ ¬ c.IsSelected e.val
instance (c : Cut G) (x : V) : Fintype (c.OtherSelectedEdge x) :=
  Subtype.fintype fun e : c.OtherOpenEdge x ↦ c.IsSelected e.val
instance (c : Cut G) (x : V) : Fintype (c.OtherTracedEdge x) :=
  Subtype.fintype fun e : c.OtherOpenEdge x ↦ ¬ c.IsSelected e.val

/-- Divide the old root labels into its retained and traced coordinates. -/
def splitRootSelection (c : Cut G) (x : V) :
    (c.RootOpenEdge x → Fin D) ≃ (c.RootSelectedEdge x → Fin D) × (c.RootTracedEdge x → Fin D) :=
  Equiv.piEquivPiSubtypeProd (fun e : c.RootOpenEdge x ↦ c.IsSelected e.val) fun _ ↦ Fin D

/-- Divide the exterior labels into retained and traced coordinates. -/
def splitOtherSelection (c : Cut G) (x : V) :
    (c.OtherOpenEdge x → Fin D) ≃ (c.OtherSelectedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D) :=
  Equiv.piEquivPiSubtypeProd (fun e : c.OtherOpenEdge x ↦ c.IsSelected e.val) fun _ ↦ Fin D

private def swapPredicates {α : Type*} (p q : α → Prop) :
    {a : Subtype p // q a.val} ≃ {a : Subtype q // p a.val} where
  toFun a := ⟨⟨a.val.val, a.property⟩, a.val.property⟩
  invFun a := ⟨⟨a.val.val, a.property⟩, a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split the selected frontier into the selected root and selected spectators. -/
def splitSelectedFrontier (c : Cut G) (x : V) :
    (c.SelectedEdge → Fin D) ≃
      (c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun e : c.SelectedEdge ↦ AtVertex x e.val.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr
      (Equiv.arrowCongr (swapPredicates c.IsSelected (fun e ↦ AtVertex x e.val)) (Equiv.refl _))
      (Equiv.arrowCongr (swapPredicates c.IsSelected (fun e ↦ ¬ AtVertex x e.val)) (Equiv.refl _)))

/-- Split the traced frontier into the traced root and traced spectators. -/
def splitTracedFrontier (c : Cut G) (x : V) :
    (c.TracedEdge → Fin D) ≃ (c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun e : c.TracedEdge ↦ AtVertex x e.val.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr
      (Equiv.arrowCongr (swapPredicates (fun e ↦ ¬ c.IsSelected e) (fun e ↦ AtVertex x e.val))
        (Equiv.refl _))
      (Equiv.arrowCongr (swapPredicates (fun e ↦ ¬ c.IsSelected e) (fun e ↦ ¬ AtVertex x e.val))
        (Equiv.refl _)))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Reassembling parent labels either by selection or by root gives the same boundary configuration. -/
theorem parentBoundary_separate (c : Cut G) (x : V)
    (a : (c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D))
    (b : (c.RootTracedEdge x → Fin D) × (c.OtherTracedEdge x → Fin D)) :
    c.splitBoundary.symm ((c.splitSelectedFrontier x).symm a, (c.splitTracedFrontier x).symm b) =
      (c.splitParentBoundary x).symm ((c.splitRootSelection x).symm (a.1, b.1),
        (c.splitOtherSelection x).symm (a.2, b.2)) := by
  funext e
  by_cases h : AtVertex x e.val <;> by_cases hs : c.IsSelected e
  all_goals
    simp [splitBoundary, splitSelectedFrontier, splitTracedFrontier, splitParentBoundary,
      splitRootSelection, splitOtherSelection, Equiv.piEquivPiSubtypeProd_symm_apply, h, hs]
    rfl


/-- The child whose selected frontier contains every fresh input and every
previously selected spectator. -/
abbrev fullDeletion (c : Cut G) (x : V) := c.child x (c.freshNeighbors x) true

private theorem fullDeletion_selected (c : Cut G) (x : V) :
    (c.fullDeletion x).selected = (c.selected.filter fun e ↦ e.1 ≠ x) ∪
      (c.freshNeighbors x).image (fun v ↦ (v, x)) := by
  simp [fullDeletion, child, eraseRoot]

private theorem fullDeletion_selected_fresh (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (e : (c.fullDeletion x).BoundaryEdge) (he : AtVertex x e.val) :
    (c.fullDeletion x).IsSelected e := by
  have hi := ((boundary_split_after_insert c (c.fullDeletion x) x hx rfl e.val).1 e.property).resolve_left
    (fun h ↦ h.2 he) |>.1
  have hl : e.val.val.1 ∈ c.freshNeighbors x ↔ G.Adj x e.val.val.1 := by
    simp [freshNeighbors, hi.1]
  have hr : e.val.val.2 ∈ c.freshNeighbors x ↔ G.Adj x e.val.val.2 := by
    simp [freshNeighbors, hi.2]
  unfold IsSelected
  rw [fullDeletion_selected]
  rcases he with he | he
  · refine Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e.val.val.2, ?_, ?_⟩)))
    · exact hr.mpr ((congrArg (fun v ↦ G.Adj v e.val.val.2) he).mp e.val.property.2)
    · exact Prod.ext rfl he.symm
  · refine Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e.val.val.1, ?_, ?_⟩)))
    · exact hl.mpr ((congrArg (fun v ↦ G.Adj v e.val.val.1) he).mp e.val.property.2.symm)
    · exact Prod.ext rfl he.symm

private theorem fullDeletion_selected_old (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (e : (c.fullDeletion x).BoundaryEdge) (he : ¬ AtVertex x e.val) :
    (c.fullDeletion x).IsSelected e ↔
      c.IsSelected ((c.childOtherEquiv (c.fullDeletion x) x hx rfl ⟨e, he⟩).val) := by
  have hleft : e.val.val.1 ≠ x := fun h ↦ he (Or.inl h)
  have hright : e.val.val.2 ≠ x := fun h ↦ he (Or.inr h)
  have hnew₁ : (e.val.val.1, e.val.val.2) ∉ (c.freshNeighbors x).image (fun v ↦ (v, x)) := by
    rintro h
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    exact hright (congrArg Prod.snd hv).symm
  have hnew₂ : (e.val.val.2, e.val.val.1) ∉ (c.freshNeighbors x).image (fun v ↦ (v, x)) := by
    rintro h
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    exact hleft (congrArg Prod.snd hv).symm
  change ((e.val.val.1, e.val.val.2) ∈ (c.fullDeletion x).selected ∨
      (e.val.val.2, e.val.val.1) ∈ (c.fullDeletion x).selected) ↔
    ((e.val.val.1, e.val.val.2) ∈ c.selected ∨ (e.val.val.2, e.val.val.1) ∈ c.selected)
  simp only [fullDeletion_selected, Finset.mem_union, hnew₁, hnew₂, or_false, Finset.mem_filter]
  exact or_congr (and_iff_left hleft) (and_iff_left hright)


def deletionSelectedFreshEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    {e : (c.fullDeletion x).SelectedEdge // AtVertex x e.val.val} ≃ c.FreshEdge x where
  toFun e := c.childFreshEquiv (c.fullDeletion x) x hx rfl ⟨e.val.val, e.property⟩
  invFun e :=
    let u := (c.childFreshEquiv (c.fullDeletion x) x hx rfl).symm e
    ⟨⟨u.val, c.fullDeletion_selected_fresh x hx u.val u.property⟩, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def deletionSelectedOtherEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    {e : (c.fullDeletion x).SelectedEdge // ¬ AtVertex x e.val.val} ≃ c.OtherSelectedEdge x where
  toFun e := ⟨c.childOtherEquiv (c.fullDeletion x) x hx rfl ⟨e.val.val, e.property⟩,
    (c.fullDeletion_selected_old x hx e.val.val e.property).1 e.val.property⟩
  invFun e :=
    let u := (c.childOtherEquiv (c.fullDeletion x) x hx rfl).symm e.val
    ⟨⟨u.val, (c.fullDeletion_selected_old x hx u.val u.property).2 e.property⟩, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def deletionTracedEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (c.fullDeletion x).TracedEdge ≃ c.OtherTracedEdge x where
  toFun e :=
    let h : ¬ AtVertex x e.val.val := fun h ↦ e.property (c.fullDeletion_selected_fresh x hx e.val h)
    ⟨c.childOtherEquiv (c.fullDeletion x) x hx rfl ⟨e.val, h⟩,
      fun hp ↦ e.property ((c.fullDeletion_selected_old x hx e.val h).2 hp)⟩
  invFun e :=
    let u := (c.childOtherEquiv (c.fullDeletion x) x hx rfl).symm e.val
    ⟨u.val, fun hs ↦ e.property ((c.fullDeletion_selected_old x hx u.val u.property).1 hs)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Selected labels on the full child are the fresh inputs and the retained spectators. -/
def splitDeletionSelected (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    ((c.fullDeletion x).SelectedEdge → Fin D) ≃
      (c.FreshEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D) :=
  (Equiv.piEquivPiSubtypeProd
    (fun e : (c.fullDeletion x).SelectedEdge ↦ AtVertex x e.val.val) (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (c.deletionSelectedFreshEquiv x hx) (Equiv.refl _))
      (Equiv.arrowCongr (c.deletionSelectedOtherEquiv x hx) (Equiv.refl _)))

/-- Traced labels on the full child are precisely the traced spectators. -/
def splitDeletionTraced (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    ((c.fullDeletion x).TracedEdge → Fin D) ≃ (c.OtherTracedEdge x → Fin D) :=
  Equiv.arrowCongr (c.deletionTracedEquiv x hx) (Equiv.refl _)

/-- The full child boundary can be reassembled from the fresh inputs and the retained and traced spectators. -/
theorem fullDeletionBoundary_separate (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : (c.FreshEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D))
    (t : c.OtherTracedEdge x → Fin D) :
    (c.fullDeletion x).splitBoundary.symm
      ((c.splitDeletionSelected x hx).symm a, (c.splitDeletionTraced x hx).symm t) =
      (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm
        (a.1, (c.splitOtherSelection x).symm (a.2, t)) := by
  funext e
  by_cases he : AtVertex x e.val
  · have hs := c.fullDeletion_selected_fresh x hx e he
    simp [splitBoundary, splitDeletionSelected, splitChildBoundary, splitOtherSelection,
      Equiv.piEquivPiSubtypeProd_symm_apply, he, hs]
    rfl
  · by_cases hs : (c.fullDeletion x).IsSelected e
    · have hs' := (c.fullDeletion_selected_old x hx e he).1 hs
      simp [splitBoundary, splitDeletionSelected, splitChildBoundary, splitOtherSelection,
        Equiv.piEquivPiSubtypeProd_symm_apply, he, hs, hs']
      rfl
    · have hs' := fun h ↦ hs ((c.fullDeletion_selected_old x hx e he).2 h)
      simp [splitBoundary, splitDeletionTraced, splitChildBoundary, splitOtherSelection,
        Equiv.piEquivPiSubtypeProd_symm_apply, he, hs]
      rw [dite_eq_right hs']
      rfl


end

end PEPSProofs.FrontierFive.Cut
