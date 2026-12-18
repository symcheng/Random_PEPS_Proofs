import PEPSProofs.FrontierEndpointGaussian

/-! A local change of augmented rows acts at precisely that endpoint of the cut amplitude. -/

open scoped Matrix BigOperators ComplexConjugate Kronecker

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev GroupedLabels (c : Cut G) (S : Finset V) (D p : ℕ) :=
  ((v : c.AugmentedSite S) → c.EndpointRows v.val D p) ×
    ((v : c.UnaugmentedSite S) → c.ExposedAt v.val → Fin D)

/-- The augmented amplitude in the endpoint-local row coordinates. -/
def groupedAmplitude (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    Matrix (c.TracedRows S D p) (c.GroupedLabels S D p) ℂ :=
  (c.augmentedAmplitude A U S).submatrix id (c.augmentedRegisterEquiv S).symm

private def physicalAt (c : Cut G) (S : Finset V) (σ : c.TracedRows S D p)
    (z : c.GroupedLabels S D p) (w : c.Remaining) : Fin p ⊕ SiteIndex G D w.val :=
  if h : w.val ∈ S then Sum.inl (z.1 ⟨w, h⟩).1 else σ ⟨w, h⟩

private def virtualAt (c : Cut G) (S : Finset V) (η : c.InternalEdge → Fin D)
    (z : c.GroupedLabels S D p) (w : c.Remaining) : SiteIndex G D w.val :=
  (c.localIndexEquiv w).symm (fun e ↦ η ⟨e.val.val, e.property⟩,
    if h : w.val ∈ S then (z.1 ⟨w, h⟩).2 else z.2 ⟨w, h⟩)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem boundary_from_group (c : Cut G) (S : Finset V) (z : c.GroupedLabels S D p)
    (w : c.Remaining) (e : c.ExposedAt w) :
    ((c.augmentedRegisterEquiv S).symm z).1 e.val =
      if h : w.val ∈ S then (z.1 ⟨w, h⟩).2 e else z.2 ⟨w, h⟩ e := by
  obtain ⟨e, he⟩ := e
  subst w
  rfl

omit [Fintype V] in
private theorem groupedVirtual (c : Cut G) (S : Finset V) (η : c.InternalEdge → Fin D)
    (z : c.GroupedLabels S D p) (w : c.Remaining) :
    c.cutAtSite w η ((c.augmentedRegisterEquiv S).symm z).1 = c.virtualAt S η z w := by
  apply (c.localIndexEquiv w).injective
  rw [c.localIndexEquiv_cutAtSite]
  change _ = c.localIndexEquiv w ((c.localIndexEquiv w).symm _)
  rw [Equiv.apply_symm_apply]
  congr 1
  funext e
  rw [c.boundary_from_group]
  split <;> rfl

/-- In grouped coordinates each surviving tensor depends on its own exposed
output labels and on no other endpoint's exposed labels. -/
theorem groupedAmplitude_apply (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (σ : c.TracedRows S D p) (z : c.GroupedLabels S D p) :
    c.groupedAmplitude A U S σ z =
      ∑ η : c.InternalEdge → Fin D, ∏ w : c.Remaining,
        partialAmplitude A U w.val (c.physicalAt S σ z w) (c.virtualAt S η z w) := by
  simp only [groupedAmplitude, Matrix.submatrix_apply, id_eq, augmentedAmplitude, Matrix.of_apply,
    cutAmplitude]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
  rw [c.groupedVirtual]
  congr 1

/-- Rotate the joint physical and exposed rows of one active tensor, keeping
all contracted input labels and every other site fixed. -/
def rotatedEndpointRows (c : Cut G) (v : c.Remaining)
    (W : Matrix (c.EndpointRows v D p) (c.EndpointRows v D p) ℂ) (A : SiteRows G D p) :
    SiteRows G D p :=
  Function.update A v.val fun s j ↦ ∑ r : c.EndpointRows v D p,
    conj (W (s, (c.localIndexEquiv v j).2) r) *
      A v.val r.1 ((c.localIndexEquiv v).symm ((c.localIndexEquiv v j).1, r.2))

private def updateGrouped (c : Cut G) (S : Finset V) (v : c.AugmentedSite S)
    (z : c.GroupedLabels S D p) (r : c.EndpointRows v.val D p) : c.GroupedLabels S D p :=
  (Function.update z.1 v r, z.2)

private theorem factors_off_rotated (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
    (σ : c.TracedRows S D p) (z : c.GroupedLabels S D p) (η : c.InternalEdge → Fin D)
    (w : c.Remaining) (hw : w ≠ v.val) (r : c.EndpointRows v.val D p) :
    partialAmplitude (c.rotatedEndpointRows v.val W A) U w.val
        (c.physicalAt S σ z w) (c.virtualAt S η z w) =
      partialAmplitude A U w.val
        (c.physicalAt S σ (c.updateGrouped S v z r) w) (c.virtualAt S η (c.updateGrouped S v z r) w) := by
  have hsite : w.val ≠ v.val.val := fun h ↦ hw (Subtype.ext h)
  have hrow : c.rotatedEndpointRows v.val W A w.val = A w.val :=
    Function.update_of_ne hsite _ _
  by_cases hs : w.val ∈ S
  · have hv : (⟨w, hs⟩ : c.AugmentedSite S) ≠ v := fun hh ↦ hw (congrArg Subtype.val hh)
    simp only [physicalAt, virtualAt, updateGrouped, dite_eq_left hs, Function.update_of_ne hv,
      partialAmplitude, hrow]
  · simp only [physicalAt, virtualAt, updateGrouped, dite_eq_right hs, partialAmplitude, hrow]

private theorem factor_at_rotated (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
    (σ : c.TracedRows S D p) (z : c.GroupedLabels S D p) (η : c.InternalEdge → Fin D) :
    partialAmplitude (c.rotatedEndpointRows v.val W A) U v.val.val
      (c.physicalAt S σ z v.val) (c.virtualAt S η z v.val) =
    ∑ r, conj (W (z.1 v) r) *
      partialAmplitude A U v.val.val (c.physicalAt S σ (c.updateGrouped S v z r) v.val)
        (c.virtualAt S η (c.updateGrouped S v z r) v.val) := by
  simp only [physicalAt, virtualAt, updateGrouped, v.property, dite_eq_left,
    partialAmplitude, hv, ite_true, rotatedEndpointRows, Function.update_self,
    Equiv.apply_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Applying a local row rotation to the tensor acts by exactly the conjugated
rotation on its exposed amplitude index and leaves all other registers fixed. -/
theorem groupedAmplitude_rotate (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
    (σ : c.TracedRows S D p) (z : c.GroupedLabels S D p) :
    c.groupedAmplitude (c.rotatedEndpointRows v.val W A) U S σ z =
      ∑ r, conj (W (z.1 v) r) *
        c.groupedAmplitude A U S σ (c.updateGrouped S v z r) := by
  simp_rw [groupedAmplitude_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val), c.factor_at_rotated A U S v hv W σ z η,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val)]
  congr 2
  refine Finset.prod_congr rfl fun w hw ↦
    c.factors_off_rotated A U S v W σ z η w (Finset.ne_of_mem_erase hw) r

abbrev OtherGroupedLabels (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) (D p : ℕ) :=
  ((w : {w : c.AugmentedSite S // w ≠ v}) → c.EndpointRows w.val.val D p) ×
    ((w : c.UnaugmentedSite S) → c.ExposedAt w.val → Fin D)

instance (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) :
    Fintype (c.OtherGroupedLabels S v D p) := by
  classical
  exact instFintypeProd _ _

instance (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) :
    Fintype (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p) :=
  instFintypeProd _ _

/-- Separate one augmented endpoint from all other grouped registers. -/
def splitGrouped (c : Cut G) (S : Finset V) (v : c.AugmentedSite S) :
    c.GroupedLabels S D p ≃ c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p :=
  (Equiv.prodCongr (Equiv.piSplitAt v (fun w ↦ c.EndpointRows w.val D p)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitGrouped_root (c : Cut G) (S : Finset V) (v : c.AugmentedSite S)
    (a : c.EndpointRows v.val D p) (s : c.OtherGroupedLabels S v D p) :
    ((c.splitGrouped S v).symm (a, s)).1 v = a := by
  simp [splitGrouped, Equiv.piSplitAt_symm_apply]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitGrouped_update (c : Cut G) (S : Finset V) (v : c.AugmentedSite S)
    (a r : c.EndpointRows v.val D p) (s : c.OtherGroupedLabels S v D p) :
    c.updateGrouped S v ((c.splitGrouped S v).symm (a, s)) r =
      (c.splitGrouped S v).symm (r, s) := by
  apply Prod.ext
  · funext w
    by_cases hw : w = v
    · subst w
      simp [updateGrouped, splitGrouped_root]
    · simp [splitGrouped, updateGrouped, hw, Equiv.piSplitAt_symm_apply]
  · rfl

/-- The amplitude in the selected endpoint/spectator factorization. -/
def endpointAmplitude (c : Cut G) (A : SiteRows G D p) (U S : Finset V) (v : c.AugmentedSite S) :
    Matrix (c.TracedRows S D p) (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p) ℂ :=
  (c.groupedAmplitude A U S).submatrix id (c.splitGrouped S v).symm

/-- Put the endpoint operation on the first factor and the identity everywhere else. -/
def endpointAction (c : Cut G) (S : Finset V) (v : c.AugmentedSite S)
    (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) :
    Matrix (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p)
      (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p) ℂ := by
  classical
  exact W ⊗ₖ (1 : Matrix (c.OtherGroupedLabels S v D p) (c.OtherGroupedLabels S v D p) ℂ)

theorem endpointAmplitude_rotate (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) :
    c.endpointAmplitude (c.rotatedEndpointRows v.val W A) U S v =
      c.endpointAmplitude A U S v * (c.endpointAction S v W)ᴴ := by
  classical
  ext σ ⟨a, s⟩
  simp only [endpointAmplitude, Matrix.submatrix_apply, id_eq, c.groupedAmplitude_rotate A U S v hv W,
    splitGrouped_root, splitGrouped_update, Matrix.mul_apply, Matrix.conjTranspose_apply,
    endpointAction, Complex.star_def]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_one, mul_zero, apply_ite, map_zero]
  rw [Finset.sum_eq_single s]
  · simp only [ite_true]
    exact mul_comm _ _
  · intro t _ hn
    simp [Ne.symm hn]
  · simp

/-- The exposed Gram rotates by conjugation at the chosen augmented endpoint. -/
theorem endpointGram_rotate (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) :
    (c.endpointAmplitude (c.rotatedEndpointRows v.val W A) U S v)ᴴ *
        c.endpointAmplitude (c.rotatedEndpointRows v.val W A) U S v =
      c.endpointAction S v W * ((c.endpointAmplitude A U S v)ᴴ * c.endpointAmplitude A U S v) *
        (c.endpointAction S v W)ᴴ := by
  rw [c.endpointAmplitude_rotate A U S v hv W, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]


/-- The selected endpoint and its spectator register are a reindexing of the
same actually augmented cut Gram. -/
theorem endpointGram_eq_augmentedGram (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) :
    let e := (c.augmentedRegisterEquiv S).trans (c.splitGrouped S v)
    (c.endpointAmplitude A U S v)ᴴ * c.endpointAmplitude A U S v =
      (c.augmentedGram A U S).submatrix e.symm e.symm := by
  dsimp only
  ext a b
  simp only [endpointAmplitude, groupedAmplitude, augmentedGram, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq, Equiv.symm_trans_apply]

/-- The normalized augmented state as seen by a selected endpoint and its spectator register. -/
def endpointNormalized (c : Cut G) (A : SiteRows G D p) (U S : Finset V) (v : c.AugmentedSite S) :
    Matrix (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p)
      (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p) ℂ :=
  let K := (c.endpointAmplitude A U S v)ᴴ * c.endpointAmplitude A U S v
  K.trace⁻¹ • K

theorem endpointNormalized_eq_augmentedState (c : Cut G) (A : SiteRows G D p)
    (U S : Finset V) (v : c.AugmentedSite S) (hS : S ⊆ U) :
    let e := (c.augmentedRegisterEquiv S).trans (c.splitGrouped S v)
    c.endpointNormalized A U S v = (c.augmentedState A U S).submatrix e.symm e.symm := by
  let e := (c.augmentedRegisterEquiv (D := D) (p := p) S).trans (c.splitGrouped S v)
  have he := c.endpointGram_eq_augmentedGram A U S v
  change _ = (c.augmentedGram A U S).submatrix e.symm e.symm at he
  have htr := Matrix.trace_submatrix_equiv e.symm (c.augmentedGram A U S)
  have hm := Matrix.trace_partialTraceRight (c.augmentedGram A U S)
  rw [c.partialTrace_augmentedGram A U S hS] at hm
  change _ = (c.augmentedState A U S).submatrix e.symm e.symm
  unfold endpointNormalized augmentedState
  rw [he]
  dsimp only
  rw [htr, ← hm]
  rfl

private theorem normalized_conjugation {J : Type*} [Fintype J] [DecidableEq J]
    (E K : Matrix J J ℂ) (h : Eᴴ * E = 1) :
    (E * K * Eᴴ).trace⁻¹ • (E * K * Eᴴ) = E * (K.trace⁻¹ • K) * Eᴴ := by
  have ht : (E * K * Eᴴ).trace = K.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [ht, Matrix.mul_smul, Matrix.smul_mul]

/-- A unitary endpoint rotation conjugates its normalized augmented density,
including the exact same trace normalization. -/
theorem endpointNormalized_rotate (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    [DecidableEq (c.EndpointRows v.val D p)] [DecidableEq (c.OtherGroupedLabels S v D p)]
    (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ) :
    let E := c.endpointAction S v (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
    c.endpointNormalized (c.rotatedEndpointRows v.val W A) U S v =
      E * c.endpointNormalized A U S v * Eᴴ := by
  dsimp only [endpointNormalized]
  rw [c.endpointGram_rotate A U S v hv W]
  apply normalized_conjugation
  have hW : (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)ᴴ *
      (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.property
  simp only [endpointAction, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hW, Matrix.one_mul, Matrix.one_kronecker_one]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]


end

end PEPSProofs.FrontierFive.Cut
