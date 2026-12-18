import PEPSProofs.FrontierGraphCut

/-! Keep the physical rows at selected active endpoints in addition to the exposed cut legs. -/

open TNLean.PEPS (IncidentEdge)
open scoped Matrix BigOperators ComplexConjugate ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev AugmentedSite (c : Cut G) (S : Finset V) := {v : c.Remaining // v.val ∈ S}
abbrev UnaugmentedSite (c : Cut G) (S : Finset V) := {v : c.Remaining // v.val ∉ S}

instance (c : Cut G) (S : Finset V) : Fintype (c.AugmentedSite S) :=
  Subtype.fintype fun v : c.Remaining ↦ v.val ∈ S
instance (c : Cut G) (S : Finset V) : Fintype (c.UnaugmentedSite S) :=
  Subtype.fintype fun v : c.Remaining ↦ v.val ∉ S

abbrev AugmentedRows (c : Cut G) (S : Finset V) (p : ℕ) := c.AugmentedSite S → Fin p
abbrev TracedRows (c : Cut G) (S : Finset V) (D p : ℕ) :=
  (v : c.UnaugmentedSite S) → Fin p ⊕ SiteIndex G D v.val.val
private abbrev AugmentedMixedRows (c : Cut G) (S : Finset V) (D p : ℕ) :=
  (v : c.AugmentedSite S) → Fin p ⊕ SiteIndex G D v.val.val

instance (c : Cut G) (S : Finset V) : Fintype (c.AugmentedRows S p) := by
  classical
  exact Pi.instFintype
instance (c : Cut G) (S : Finset V) : Fintype (c.TracedRows S D p) := by
  classical
  exact Pi.instFintype
private instance (c : Cut G) (S : Finset V) : Fintype (c.AugmentedMixedRows S D p) := by
  classical
  exact Pi.instFintype

/-- Divide all site output labels into the kept endpoints and the traced sites. -/
def splitRows (c : Cut G) (S : Finset V) :
    c.CutRows D p ≃ c.AugmentedMixedRows S D p × c.TracedRows S D p :=
  Equiv.piEquivPiSubtypeProd (fun v : c.Remaining ↦ v.val ∈ S) fun v ↦
    Fin p ⊕ SiteIndex G D v.val

/-- Embed the kept physical labels into the physical-or-identity alphabet. -/
def physicalIntoMixed (c : Cut G) (S : Finset V) :
    c.AugmentedRows S p ↪ c.AugmentedMixedRows S D p where
  toFun f v := Sum.inl (f v)
  inj' _ _ h := funext fun v ↦ Sum.inl.inj (congrFun h v)

private theorem cutAmplitude_eq_zero_of_inactive_label (c : Cut G) (A : SiteRows G D p)
    (U : Finset V) (v : c.Remaining) (hv : v.val ∈ U) (σ : c.CutRows D p)
    (b : c.BoundaryEdge → Fin D) (j : SiteIndex G D v.val) (hj : σ v = .inr j) :
    c.cutAmplitude A U σ b = 0 := by
  rw [cutAmplitude, Matrix.of_apply]
  refine Finset.sum_eq_zero fun η _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) ?_
  simp [partialAmplitude, hv, hj]

/-- At endpoints in `S`, keep the physical labels open. For (S \subseteq U)
the discarded virtual output alphabet vanishes at each retained endpoint. -/
def augmentedAmplitude (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    Matrix (c.TracedRows S D p) ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p) ℂ :=
  Matrix.of fun σ j ↦ c.cutAmplitude A U
    ((c.splitRows S).symm (c.physicalIntoMixed S j.2, σ)) j.1

/-- The Gram before tracing the physical rows of the selected active endpoints. -/
def augmentedGram (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    Matrix ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p)
      ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p) ℂ :=
  (c.augmentedAmplitude A U S)ᴴ * c.augmentedAmplitude A U S

theorem augmentedGram_posSemidef (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    (c.augmentedGram A U S).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

private theorem exists_right_of_not_in_physical (c : Cut G) (S : Finset V)
    (r : c.AugmentedMixedRows S D p) (h : ¬ ∃ f, c.physicalIntoMixed S f = r) :
    ∃ w, ∃ t : SiteIndex G D w.val.val, r w = Sum.inr t := by
  classical
  by_contra! h'
  have hcoord (w : c.AugmentedSite S) : ∃ s : Fin p, r w = .inl s := by
    cases hw : r w with
    | inl a => exact ⟨a, rfl⟩
    | inr t => exact False.elim (h' w t hw)
  choose s hs using hcoord
  exact h ⟨s, funext (fun w ↦ (hs w).symm)⟩

/-- Tracing the kept physical registers gives the original cut Gram, provided
every endpoint with a kept physical register is active. -/
theorem partialTrace_augmentedGram (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (hS : S ⊆ U) : Matrix.partialTraceRight (c.augmentedGram A U S) = c.cutGram A U := by
  classical
  let E := (c.physicalIntoMixed (D := D) (p := p) S).prodMap (Function.Embedding.refl (c.TracedRows S D p))
  let f (b b' : c.BoundaryEdge → Fin D) (a : c.AugmentedMixedRows S D p × c.TracedRows S D p) :=
    star (c.cutAmplitude A U ((c.splitRows S).symm a) b) *
      c.cutAmplitude A U ((c.splitRows S).symm a) b'
  have hsum (b b' : c.BoundaryEdge → Fin D) :
      (∑ a, f b b' (E a)) = ∑ a, f b b' a := by
    rw [← Finset.sum_map]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have h : ¬ ∃ q, c.physicalIntoMixed S q = a.1 := by
      rintro ⟨q, hq⟩
      exact ha (Finset.mem_map.mpr ⟨(q, a.2), Finset.mem_univ _, Prod.ext hq rfl⟩)
    obtain ⟨v, j, hj⟩ := c.exists_right_of_not_in_physical S a.1 h
    have hrow : (c.splitRows S).symm a v.val = .inr j := by
      simpa only [splitRows, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left v.property] using hj
    have hz := c.cutAmplitude_eq_zero_of_inactive_label A U v.val (hS v.property)
      ((c.splitRows S).symm a) b' j hrow
    simp [f, hz]
  ext b b'
  simp only [Matrix.partialTraceRight_apply, augmentedGram, Matrix.mul_apply,
    Matrix.conjTranspose_apply, augmentedAmplitude, Matrix.of_apply, cutGram]
  change (∑ a : c.AugmentedRows S p, ∑ t : c.TracedRows S D p, f b b' (E (a, t))) = _
  let : Fintype (c.AugmentedRows S p × c.TracedRows S D p) := instFintypeProd _ _
  calc
    _ = ∑ a, f b b' (E a) := (Fintype.sum_prod_type (fun a ↦ f b b' (E a))).symm
    _ = ∑ a, f b b' a := hsum b b'
    _ = _ := (c.splitRows S).symm.sum_comp
      (fun σ ↦ star (c.cutAmplitude A U σ b) * c.cutAmplitude A U σ b')

/-- Normalize the augmented Gram by the same trace as the ordinary cut state. -/
def augmentedState (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    Matrix ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p)
      ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p) ℂ :=
  (c.cutGram A U).trace⁻¹ • c.augmentedGram A U S

theorem partialTrace_augmentedState (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (hS : S ⊆ U) :
    Matrix.partialTraceRight (c.augmentedState A U S) = c.cutState A U := by
  rw [augmentedState, Matrix.partialTraceRight_smul, c.partialTrace_augmentedGram A U S hS]
  rfl

theorem augmentedState_trace (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (hS : S ⊆ U) (h : (c.cutGram A U).trace ≠ 0) : (c.augmentedState A U S).trace = 1 := by
  rw [← Matrix.trace_partialTraceRight, c.partialTrace_augmentedState A U S hS, c.cutState_trace A U h]

theorem augmentedState_posSemidef (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    (c.augmentedState A U S).PosSemidef :=
  (c.augmentedGram_posSemidef A U S).smul
    (inv_nonneg.mpr (c.cutGram_posSemidef A U).trace_nonneg)

/-- The unique surviving endpoint carrying an exposed bond label. -/
def exposedEndpoint (c : Cut G) (e : c.BoundaryEdge) : c.Remaining :=
  if h : e.val.val.1 ∉ c.removed then ⟨e.val.val.1, h⟩
  else ⟨e.val.val.2, e.property.resolve_right (fun hl ↦ h hl.1) |>.2⟩

abbrev ExposedAt (c : Cut G) (v : c.Remaining) := {e : c.BoundaryEdge // c.exposedEndpoint e = v}

instance (c : Cut G) (v : c.Remaining) : Fintype (c.ExposedAt v) := by
  classical
  exact Subtype.fintype (fun e ↦ c.exposedEndpoint e = v)

/-- Group each kept physical label with every exposed virtual label at that
endpoint. The other exposed labels have their own exterior registers. -/
def augmentedRegisterEquiv (c : Cut G) (S : Finset V) :
    ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p) ≃
      ((v : c.AugmentedSite S) → Fin p × (c.ExposedAt v.val → Fin D)) ×
      ((v : c.UnaugmentedSite S) → c.ExposedAt v.val → Fin D) where
  toFun z :=
    (fun v ↦ (z.2 v, fun e ↦ z.1 e.val), fun _ e ↦ z.1 e.val)
  invFun z :=
    (fun e ↦ if h : (c.exposedEndpoint e).val ∈ S then
      (z.1 ⟨c.exposedEndpoint e, h⟩).2 ⟨e, rfl⟩
     else z.2 ⟨c.exposedEndpoint e, h⟩ ⟨e, rfl⟩,
    fun v ↦ (z.1 v).1)
  left_inv z := by
    apply Prod.ext
    · funext e
      dsimp only
      split <;> rfl
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext v
      obtain ⟨v, hv⟩ := v
      apply Prod.ext
      · rfl
      · funext e
        obtain ⟨e, he⟩ := e
        change c.exposedEndpoint e = v at he
        subst v
        simp only [dite_eq_left hv]
    · funext v e
      obtain ⟨v, hv⟩ := v
      obtain ⟨e, he⟩ := e
      change c.exposedEndpoint e = v at he
      subst v
      simp only [dite_eq_right hv]

/-- The grouped Haar register contains the physical index and one virtual
index for each exposed edge at the endpoint. -/
theorem card_augmentedRegister (c : Cut G) (v : c.Remaining) :
    Fintype.card (Fin p × (c.ExposedAt v → Fin D)) = p * D ^ Fintype.card (c.ExposedAt v) := by
  classical
  simp


omit [Fintype V] [DecidableRel G.Adj] in
theorem exposedEndpoint_incident (c : Cut G) (e : c.BoundaryEdge) :
    e.val.val.1 = (c.exposedEndpoint e).val ∨ e.val.val.2 = (c.exposedEndpoint e).val := by
  unfold exposedEndpoint
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem exposedEndpoint_eq_of_incident (c : Cut G) (v : c.Remaining) (e : c.BoundaryEdge)
    (he : e.val.val.1 = v.val ∨ e.val.val.2 = v.val) : c.exposedEndpoint e = v := by
  apply Subtype.ext
  have hv := v.property
  unfold exposedEndpoint
  split
  · rename_i hf
    have hs := (e.property.resolve_left (fun h ↦ hf h.1)).2
    exact he.elim id (fun hh ↦ False.elim (hv (hh ▸ hs)))
  · rename_i hf
    exact he.elim (fun hh ↦ False.elim (hf (hh.symm ▸ hv))) id


/-- The internal half-edges incident to one surviving endpoint. -/
abbrev ContractedAt (c : Cut G) (v : c.Remaining) :=
  {e : IncidentEdge G v.val // c.IsInternal e.val}

instance (c : Cut G) (v : c.Remaining) : Fintype (c.ContractedAt v) :=
  Subtype.fintype fun e : IncidentEdge G v.val ↦ c.IsInternal e.val

private def exposedFromLocal (c : Cut G) (v : c.Remaining) (e : IncidentEdge G v.val)
    (h : ¬ c.IsInternal e.val) : c.ExposedAt v :=
  ⟨⟨e.val, c.boundary_of_not_internal v e h⟩,
    c.exposedEndpoint_eq_of_incident v ⟨e.val, c.boundary_of_not_internal v e h⟩ e.property⟩

private def localFromExposed (c : Cut G) (v : c.Remaining) (e : c.ExposedAt v) :
    IncidentEdge G v.val :=
  ⟨e.val.val, (congrArg (fun w : c.Remaining ↦ e.val.val.val.1 = w.val ∨
    e.val.val.val.2 = w.val) e.property).mp (c.exposedEndpoint_incident e.val)⟩

/-- Every root virtual label factors into its contracted and exposed virtual labels. -/
def localIndexEquiv (c : Cut G) (v : c.Remaining) :
    SiteIndex G D v.val ≃ (c.ContractedAt v → Fin D) × (c.ExposedAt v → Fin D) where
  toFun η := (fun e ↦ η e.val, fun e ↦ η (c.localFromExposed v e))
  invFun z e := if h : c.IsInternal e.val then z.1 ⟨e, h⟩
    else z.2 (c.exposedFromLocal v e h)
  left_inv η := by
    funext e
    dsimp only
    split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext e
      simp only [dite_eq_left e.property]
    · funext e
      have hnot : ¬ c.IsInternal e.val.val := by
        intro h
        exact e.val.property.elim (fun h' ↦ h.1 h'.1) (fun h' ↦ h.2 h'.2)
      dsimp only
      split
      · rename_i h
        exact False.elim (hnot h)
      · rfl

/-- Group one active site's native physical and virtual labels into its
augmented outgoing row and contracted incoming column. -/
def endpointMatrixIndex (c : Cut G) (v : c.Remaining) :
    (Fin p × SiteIndex G D v.val) ≃
      (Fin p × (c.ExposedAt v → Fin D)) × (c.ContractedAt v → Fin D) :=
  (Equiv.prodCongr (Equiv.refl _) (c.localIndexEquiv v)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

omit [Fintype V] in
/-- Contracting the network only reads the local restrictions of its two bond configurations. -/
theorem localIndexEquiv_cutAtSite (c : Cut G) (v : c.Remaining) (η : c.InternalEdge → Fin D)
    (b : c.BoundaryEdge → Fin D) :
    c.localIndexEquiv v (c.cutAtSite v η b) =
      (fun e ↦ η ⟨e.val.val, e.property⟩, fun e ↦ b e.val) := by
  apply Prod.ext
  · funext e
    change c.cutAtSite v η b e.val = _
    simp only [cutAtSite, dite_eq_left e.property]
  · funext e
    have hnot : ¬ c.IsInternal e.val.val := by
      intro h
      exact e.val.property.elim (fun h' ↦ h.1 h'.1) (fun h' ↦ h.2 h'.2)
    change c.cutAtSite v η b (c.localFromExposed v e) = _
    unfold localFromExposed
    simp only [cutAtSite, dite_eq_right hnot]


end

end PEPSProofs.FrontierFive.Cut
