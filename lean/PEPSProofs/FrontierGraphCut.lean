import PEPSProofs.FrontierInduction
import PEPSProofs.GraphPartial
import QICLean.Channel.PartialTrace
import Mathlib.Data.Fintype.Prod

/-! The normalized reduced state on the exposed edges of an actual PEPS cut. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped Matrix BigOperators ComplexConjugate ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Vertices at which tensors survive deletion. -/
abbrev Remaining (c : Cut G) := {v : V // v ∉ c.removed}

abbrev IsInternal (c : Cut G) (e : Edge G) : Prop :=
  e.val.1 ∉ c.removed ∧ e.val.2 ∉ c.removed

abbrev IsBoundary (c : Cut G) (e : Edge G) : Prop :=
  (e.val.1 ∈ c.removed ∧ e.val.2 ∉ c.removed) ∨
    (e.val.1 ∉ c.removed ∧ e.val.2 ∈ c.removed)

/-- Bond indices summed in a cut amplitude. -/
abbrev InternalEdge (c : Cut G) := {e : Edge G // c.IsInternal e}

/-- The exposed half-edges, indexed by the bond with exactly one surviving endpoint. -/
abbrev BoundaryEdge (c : Cut G) := {e : Edge G // c.IsBoundary e}

omit [Fintype V] [DecidableRel G.Adj] in
theorem boundary_of_not_internal (c : Cut G) (v : c.Remaining)
    (e : IncidentEdge G v.val) (h : ¬ c.IsInternal e.val) : c.IsBoundary e.val := by
  have hv := v.property
  rcases e.property with hleft | hright
  · exact Or.inr ⟨hleft.symm ▸ hv, by by_contra hr; exact h ⟨hleft.symm ▸ hv, hr⟩⟩
  · exact Or.inl ⟨by by_contra hl; exact h ⟨hl, hright.symm ▸ hv⟩, hright.symm ▸ hv⟩

/-- Merge a configuration on internal and exposed edges at a surviving vertex. -/
def cutAtSite (c : Cut G) (v : c.Remaining) (η : c.InternalEdge → Fin D)
    (b : c.BoundaryEdge → Fin D) : SiteIndex G D v.val :=
  fun e ↦ if h : c.IsInternal e.val then η ⟨e.val, h⟩
    else b ⟨e.val, c.boundary_of_not_internal v e h⟩

/-- Physical output at an active site, or the identity output at an inactive site. -/
abbrev CutRows (c : Cut G) (D p : ℕ) := (v : c.Remaining) → Fin p ⊕ SiteIndex G D v.val

/-- Amplitude after contracting exactly the internal edges of the surviving network. -/
def cutAmplitude (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.CutRows D p) (c.BoundaryEdge → Fin D) ℂ :=
  Matrix.of fun σ b ↦ ∑ η : c.InternalEdge → Fin D, ∏ v : c.Remaining,
    partialAmplitude A U v.val (σ v) (c.cutAtSite v η b)

/-- The cut amplitude only uses site rows and activities at surviving vertices. -/
theorem cutAmplitude_congr (c : Cut G) {A B : SiteRows G D p} {U U' : Finset V}
    (hA : ∀ v : c.Remaining, A v.val = B v.val)
    (hU : ∀ v : c.Remaining, v.val ∈ U ↔ v.val ∈ U') :
    c.cutAmplitude A U = c.cutAmplitude B U' := by
  ext σ b
  simp only [cutAmplitude, Matrix.of_apply]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  simp only [partialAmplitude, hA v, hU v]

/-- Open-edge Gram in the external index convention used by `cavityKernel`. -/
def cutGram (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ :=
  (c.cutAmplitude A U)ᴴ * c.cutAmplitude A U

/-- A cut Gram is positive semidefinite for every deterministic tensor input. -/
theorem cutGram_posSemidef (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    (c.cutGram A U).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Normalize the Gram by its trace, with the zero convention for zero amplitude. -/
def cutState (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ :=
  (c.cutGram A U).trace⁻¹ • c.cutGram A U

theorem cutState_posSemidef (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    (c.cutState A U).PosSemidef :=
  (c.cutGram_posSemidef A U).smul (inv_nonneg.mpr (c.cutGram_posSemidef A U).trace_nonneg)

theorem cutState_trace (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (h : (c.cutGram A U).trace ≠ 0) : (c.cutState A U).trace = 1 := by
  simp [cutState, Matrix.trace_smul, inv_mul_cancel₀ h]

/-- The two-layer form of the amplitude Gram. -/
theorem cutGram_apply (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (b b' : c.BoundaryEdge → Fin D) :
    c.cutGram A U b b' =
      ∑ ket : c.InternalEdge → Fin D, ∑ bra : c.InternalEdge → Fin D, ∏ v : c.Remaining,
        activityOperators A U v.val (c.cutAtSite v ket b') (c.cutAtSite v bra b) := by
  classical
  let rows (v : c.Remaining) : Finset (Fin p ⊕ SiteIndex G D v.val) := Finset.univ
  let layer (z : c.BoundaryEdge → Fin D) (v : c.Remaining) (s : Fin p ⊕ SiteIndex G D v.val)
      (η : c.InternalEdge → Fin D) := partialAmplitude A U v.val s (c.cutAtSite v η z)
  have h := finite_double_layer_pairing rows (layer b') (layer b)
  calc
    _ = ∑ σ ∈ Fintype.piFinset rows,
        (∑ η, ∏ v, layer b' v (σ v) η) * star (∑ η, ∏ v, layer b v (σ v) η) := by
      simp only [cutGram, cutAmplitude, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, rows, Fintype.piFinset_univ, layer]
      exact Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _
    _ = _ := by
      rw [h]
      refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦
        Finset.prod_congr rfl fun v _ ↦ ?_
      exact partialAmplitude_gram A U v.val (c.cutAtSite v ket b') (c.cutAtSite v bra b)

/-- Select precisely the exposed bonds selected by the oriented frontier cut. -/
abbrev IsSelected (c : Cut G) (e : c.BoundaryEdge) : Prop :=
  (e.val.val.1, e.val.val.2) ∈ c.selected ∨ (e.val.val.2, e.val.val.1) ∈ c.selected

abbrev SelectedEdge (c : Cut G) := {e : c.BoundaryEdge // c.IsSelected e}

abbrev TracedEdge (c : Cut G) := {e : c.BoundaryEdge // ¬ c.IsSelected e}

instance (c : Cut G) : Fintype c.SelectedEdge :=
  Subtype.fintype c.IsSelected

instance (c : Cut G) : Fintype c.TracedEdge :=
  Subtype.fintype fun e ↦ ¬ c.IsSelected e

private def selectedBond (c : Cut G) (q : c.selected) : c.SelectedEdge := by
  obtain ⟨hAdj, hx, hy⟩ := c.valid q.val q.property
  refine ⟨⟨Edge.ofAdj hAdj, ?_⟩, ?_⟩
  · rcases Edge.ofAdj_endpoints hAdj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨ha.symm ▸ hx, hb.symm ▸ hy⟩
    · exact Or.inl ⟨ha.symm ▸ hy, hb.symm ▸ hx⟩
  · change ((Edge.ofAdj hAdj).val.1, (Edge.ofAdj hAdj).val.2) ∈ c.selected ∨
      ((Edge.ofAdj hAdj).val.2, (Edge.ofAdj hAdj).val.1) ∈ c.selected
    rcases Edge.ofAdj_endpoints hAdj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl (by rw [ha, hb]; exact q.property)
    · exact Or.inr (by rw [ha, hb]; exact q.property)

private def selectedPair (c : Cut G) (e : c.SelectedEdge) : c.selected :=
  if h : (e.val.val.val.1, e.val.val.val.2) ∈ c.selected then
    ⟨(e.val.val.val.1, e.val.val.val.2), h⟩
  else ⟨(e.val.val.val.2, e.val.val.val.1), e.property.resolve_left h⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selectedBond_val (c : Cut G) (q : c.selected) :
    (c.selectedBond q).val.val = Edge.ofAdj (c.valid q.val q.property).1 := rfl

/-- The oriented pairs of the frontier recursion index exactly the selected
surviving half-edges of the cut amplitude. -/
def selectedEdgeEquiv (c : Cut G) : c.selected ≃ c.SelectedEdge where
  toFun := c.selectedBond
  invFun := c.selectedPair
  left_inv q := by
    obtain ⟨hAdj, hx, hy⟩ := c.valid q.val q.property
    have hrev : q.val.swap ∉ c.selected := fun hr ↦ hx (c.valid _ hr).2.2
    apply Subtype.ext
    obtain hh | hh := Edge.ofAdj_endpoints hAdj
    · have hpair : (c.selectedBond q).val.val.val = q.val := Prod.ext hh.1 hh.2
      have hm : ((c.selectedBond q).val.val.val.1, (c.selectedBond q).val.val.val.2) ∈
          c.selected := by simpa only [hpair] using q.property
      rw [selectedPair, dite_eq_left hm]
      exact hpair
    · have hpair : (c.selectedBond q).val.val.val = q.val.swap := Prod.ext hh.1 hh.2
      have hm : ((c.selectedBond q).val.val.val.1, (c.selectedBond q).val.val.val.2) ∉
          c.selected := by simpa only [hpair] using hrev
      rw [selectedPair, dite_eq_right hm]
      exact congrArg Prod.swap hpair
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    rw [selectedBond_val]
    apply Edge.ofAdj_eq_of_endpoints
    unfold selectedPair
    split
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Split the open labels into retained and separately traced legs. -/
def splitBoundary (c : Cut G) :
    (c.BoundaryEdge → Fin D) ≃ (c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D) :=
  Equiv.piEquivPiSubtypeProd c.IsSelected fun _ ↦ Fin D

/-- The state on the selected cut legs, tracing the others separately. -/
def selectedState (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ :=
  Matrix.partialTraceRight
    ((c.cutState A U).submatrix c.splitBoundary.symm c.splitBoundary.symm)

theorem selectedState_posSemidef (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    (c.selectedState A U).PosSemidef :=
  ((c.cutState_posSemidef A U).submatrix c.splitBoundary.symm).partialTraceRight

/-- The selected state is insensitive to the data on deleted sites. -/
theorem selectedState_congr (c : Cut G) {A B : SiteRows G D p} {U U' : Finset V}
    (hA : ∀ v : c.Remaining, A v.val = B v.val)
    (hU : ∀ v : c.Remaining, v.val ∈ U ↔ v.val ∈ U') :
    c.selectedState A U = c.selectedState B U' := by
  rw [selectedState, selectedState, cutState, cutState, cutGram, cutGram, c.cutAmplitude_congr hA hU]

theorem selectedState_trace (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (h : (c.cutGram A U).trace ≠ 0) : (c.selectedState A U).trace = 1 := by
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) :=
    instFintypeProd _ _
  rw [selectedState, Matrix.trace_partialTraceRight]
  rw [Matrix.trace_submatrix_equiv (c.splitBoundary (D := D)).symm, c.cutState_trace A U h]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem boundary_iff_incident (c : Cut G) (v : V) (h : c.removed = {v})
    (e : Edge G) : c.IsBoundary e ↔ e.val.1 = v ∨ e.val.2 = v := by
  have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
  simp only [IsBoundary, h, Finset.mem_singleton]
  exact ⟨fun he ↦ he.elim (fun hx ↦ Or.inl hx.1) (fun hx ↦ Or.inr hx.2),
    fun he ↦ he.elim (fun hx ↦ Or.inl ⟨hx, hx ▸ hne.symm⟩)
      (fun hx ↦ Or.inr ⟨hx ▸ hne, hx⟩)⟩

/-- Exposed half-edges at a one-hole cut are the incident edges of the hole. -/
def oneHoleBoundaryEquiv (c : Cut G) (v : V) (h : c.removed = {v}) :
    c.BoundaryEdge ≃ IncidentEdge G v :=
  Equiv.subtypeEquivRight fun e ↦ c.boundary_iff_incident v h e

private def oneHoleConfigEquiv (c : Cut G) (v : V) (h : c.removed = {v}) :
    (Edge G → Fin D) ≃ (c.InternalEdge → Fin D) × SiteIndex G D v :=
  (Equiv.piEquivPiSubtypeProd c.IsInternal (fun _ ↦ Fin D)).trans <|
    Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.subtypeEquivRight (fun e ↦ by
        simp only [IsInternal, h, Finset.mem_singleton, not_and_or, not_not])) (Equiv.refl _))

omit [Fintype V] in
private theorem oneHoleConfigEquiv_apply_snd (c : Cut G) (v : V) (h : c.removed = {v})
    (η : Edge G → Fin D) :
    (c.oneHoleConfigEquiv v h η).2 = atSite v η := rfl

omit [Fintype V] in
private theorem cutAtSite_oneHole (c : Cut G) (v : V) (h : c.removed = {v})
    (η : Edge G → Fin D) (w : c.Remaining) :
    c.cutAtSite w (c.oneHoleConfigEquiv v h η).1
        ((c.oneHoleConfigEquiv v h η).2 ∘ c.oneHoleBoundaryEquiv v h) = atSite w.val η := by
  funext e
  unfold cutAtSite
  split
  · rfl
  · rfl

/-- Reindex the one-hole PEPS environment using its exposed half-edges. -/
def oneHoleIndexEquiv (c : Cut G) (v : V) (h : c.removed = {v}) :
    SiteIndex G D v ≃ (c.BoundaryEdge → Fin D) :=
  Equiv.arrowCongr (c.oneHoleBoundaryEquiv v h).symm (Equiv.refl _)

/-- Removing a single site gives exactly the existing unnormalized cavity kernel,
with the same complex-conjugate order and no extra scalar factors. -/
theorem cutGram_oneHole (c : Cut G) (v : V) (h : c.removed = {v})
    (A : SiteRows G D p) (U : Finset V) :
    (c.cutGram A U).submatrix (c.oneHoleIndexEquiv v h) (c.oneHoleIndexEquiv v h) =
      cavityKernel (activityOperators A U) v := by
  classical
  let e := c.oneHoleConfigEquiv (D := D) v h
  have hsnd (z : (c.InternalEdge → Fin D) × SiteIndex G D v) :
      atSite v (e.symm z) = z.2 := by
    rw [← c.oneHoleConfigEquiv_apply_snd v h, e.apply_symm_apply]
  have hsite (z : (c.InternalEdge → Fin D) × SiteIndex G D v) (w : c.Remaining) :
      c.cutAtSite w z.1 (c.oneHoleIndexEquiv v h z.2) = atSite w.val (e.symm z) := by
    have hx := c.cutAtSite_oneHole v h (e.symm z) w
    change c.cutAtSite w (e (e.symm z)).1 ((e (e.symm z)).2 ∘ c.oneHoleBoundaryEquiv v h) = _ at hx
    rw [e.apply_symm_apply] at hx
    exact hx
  have hpair (ket bra : (c.InternalEdge → Fin D) × SiteIndex G D v) :
      (∏ w ∈ Finset.univ.erase v,
        activityOperators A U w (atSite w (e.symm ket)) (atSite w (e.symm bra))) =
      ∏ w : c.Remaining, activityOperators A U w.val
        (c.cutAtSite w ket.1 (c.oneHoleIndexEquiv v h ket.2))
        (c.cutAtSite w bra.1 (c.oneHoleIndexEquiv v h bra.2)) := by
    simp_rw [hsite]
    exact Finset.prod_subtype _ (fun w ↦ by simp [h]) _
  have hsum (f : (Edge G → Fin D) → ℂ) :
      (∑ η, f η) = ∑ z, f (e.symm z) := (e.symm.sum_comp f).symm
  ext i j
  simp only [Matrix.submatrix_apply, cutGram_apply]
  unfold cavityKernel
  rw [hsum]
  simp_rw [hsum, hsnd, hpair, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ket _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun bra _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- Normalization also agrees with the one-hole cavity state. -/
theorem cutState_oneHole (c : Cut G) (v : V) (h : c.removed = {v})
    (A : SiteRows G D p) (U : Finset V) :
    (c.cutState A U).submatrix (c.oneHoleIndexEquiv v h) (c.oneHoleIndexEquiv v h) =
      cavityState (activityOperators A U) v := by
  have heq := c.cutGram_oneHole v h A U
  have htr : (cavityKernel (activityOperators A U) v).trace = (c.cutGram A U).trace := by
    rw [← heq]
    change (∑ i, c.cutGram A U (c.oneHoleIndexEquiv v h i) (c.oneHoleIndexEquiv v h i)) =
      (c.cutGram A U).trace
    exact (c.oneHoleIndexEquiv v h).sum_comp fun z ↦ c.cutGram A U z z
  ext i j
  simp only [cutState, cavityState, htr, Matrix.submatrix_apply, Matrix.smul_apply]
  rw [← heq, Matrix.submatrix_apply]

/-- At a one-hole cut, the selected state is the corresponding marginal of the cavity state. -/
theorem selectedState_oneHole (c : Cut G) (v : V) (h : c.removed = {v})
    (A : SiteRows G D p) (U : Finset V) :
    c.selectedState A U = Matrix.partialTraceRight
      ((cavityState (activityOperators A U) v).submatrix
        ((c.oneHoleIndexEquiv v h).symm ∘ c.splitBoundary.symm)
        ((c.oneHoleIndexEquiv v h).symm ∘ c.splitBoundary.symm)) := by
  rw [selectedState, ← c.cutState_oneHole v h A U, Matrix.submatrix_submatrix]
  congr 1

/-- The one-hole sectors of the frontier induction all remove the same site. -/
theorem oneHoleSector_removed (v : V) (J : Finset V) :
    (oneHoleSector (G := G) v J).removed = {v} := rfl

/-- Change the selected legs without changing which sites are deleted. -/
def restrict (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected) : Cut G where
  removed := c.removed
  selected := S
  valid e he := c.valid e (hS he)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem isSelected_of_restrict (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected)
    {e : c.BoundaryEdge} (he : (c.restrict S hS).IsSelected e) : c.IsSelected e :=
  he.elim (fun h ↦ Or.inl (hS h)) (fun h ↦ Or.inr (hS h))

abbrev IsSelectedBy (c : Cut G) (S : Finset (V × V)) (e : c.BoundaryEdge) : Prop :=
  (e.val.val.1, e.val.val.2) ∈ S ∨ (e.val.val.2, e.val.val.1) ∈ S

abbrev NewlyTraced (c : Cut G) (S : Finset (V × V)) :=
  {e : c.SelectedEdge // ¬ c.IsSelectedBy S e.val}

instance instFintypeNewlyTraced (c : Cut G) (S : Finset (V × V)) : Fintype (c.NewlyTraced S) :=
  Subtype.fintype fun e : c.SelectedEdge ↦ ¬ c.IsSelectedBy S e.val

instance (c : Cut G) (S : Finset (V × V)) : Fintype (c.NewlyTraced S → Fin D) := by
  classical
  letI := c.instFintypeNewlyTraced S
  exact Pi.instFintype

/-- Split the old selected labels into the new selection and the legs that are
traced in the second partial trace. -/
def splitSelected (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected) :
    (c.SelectedEdge → Fin D) ≃
      ((c.restrict S hS).SelectedEdge → Fin D) ×
      (c.NewlyTraced S → Fin D) :=
  let nested := Equiv.piEquivPiSubtypeProd
    (fun e : c.SelectedEdge ↦ (c.restrict S hS).IsSelected e.val) (fun _ ↦ Fin D)
  let kept := Equiv.subtypeSubtypeEquivSubtype (c.isSelected_of_restrict S hS)
  nested.trans (Equiv.prodCongr (Equiv.arrowCongr kept (Equiv.refl _)) (Equiv.refl _))

private def movedTraced (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected) :
    {e : (c.restrict S hS).TracedEdge // c.IsSelected e.val} ≃
      c.NewlyTraced S where
  toFun e := ⟨⟨e.val.val, e.property⟩, e.val.property⟩
  invFun e := ⟨⟨e.val.val, e.property⟩, e.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def oldTraced (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected) :
    {e : (c.restrict S hS).TracedEdge // ¬ c.IsSelected e.val} ≃ c.TracedEdge where
  toFun e := ⟨e.val.val, e.property⟩
  invFun e := ⟨⟨e.val, fun h ↦ e.property (c.isSelected_of_restrict S hS h)⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def splitTraced (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected) :
    ((c.restrict S hS).TracedEdge → Fin D) ≃
      (c.NewlyTraced S → Fin D) ×
      (c.TracedEdge → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun e : (c.restrict S hS).TracedEdge ↦ c.IsSelected e.val)
    (fun _ ↦ Fin D)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (c.movedTraced S hS) (Equiv.refl _))
      (Equiv.arrowCongr (c.oldTraced S hS) (Equiv.refl _)))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitBoundary_restrict (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected)
    (b : (c.restrict S hS).SelectedEdge → Fin D) (t : (c.restrict S hS).TracedEdge → Fin D) :
    (c.restrict S hS).splitBoundary.symm (b, t) =
      c.splitBoundary.symm
        ((c.splitSelected S hS).symm (b, (c.splitTraced S hS t).1), (c.splitTraced S hS t).2) := by
  ext e
  by_cases h : c.IsSelected e
  · by_cases hs : (c.restrict S hS).IsSelected e
    · simp [splitBoundary, splitSelected, h, hs, Equiv.piEquivPiSubtypeProd]
      rfl
    · simp [splitBoundary, splitSelected, splitTraced, movedTraced, h, hs,
        Equiv.piEquivPiSubtypeProd]
      rfl
  · have hs : ¬ (c.restrict S hS).IsSelected e := fun hs ↦ h (c.isSelected_of_restrict S hS hs)
    simp [splitBoundary, splitTraced, oldTraced, h, hs, Equiv.piEquivPiSubtypeProd]

/-- Tracing a further subset of exposed legs agrees with tracing the union of
the two sets in one step. The normalized state and the cut are shared. -/
theorem selectedState_restrict (c : Cut G) (S : Finset (V × V)) (hS : S ⊆ c.selected)
    (A : SiteRows G D p) (U : Finset V) :
    (c.restrict S hS).selectedState A U = Matrix.partialTraceRight
      ((c.selectedState A U).submatrix (c.splitSelected S hS).symm (c.splitSelected S hS).symm) := by
  let : Fintype ((c.NewlyTraced S → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  ext b b'
  simp only [selectedState, Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
  rw [← (c.splitTraced S hS).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [splitBoundary_restrict, splitBoundary_restrict, Equiv.apply_symm_apply]
  rfl

end

end PEPSProofs.FrontierFive.Cut
