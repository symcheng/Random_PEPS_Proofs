import PEPSProofs.FrontierInitialBound
import PEPSProofs.FrontierHaarGraphProduct
import PEPSProofs.FrontierBoundaryBasis

/-! Number the endpoint product of the actual augmented cut. -/

open MeasureTheory
open scoped Matrix BigOperators Kronecker ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

open FrontierHaar QICLean.ComplexGaussian

noncomputable section

variable {D : ℕ} [NeZero D]

private def boundaryOfFnIndex : {n : ℕ} → (es : Fin n → Endpoint D) →
    ((i : Fin n) → Fin (es i).Dim) ≃ BoundaryIndex (haarListOfFn es)
  | 0, es => by
      haveI : Unique ((i : Fin 0) → Fin (es i).Dim) :=
        ⟨⟨fun i ↦ i.elim0⟩, fun f ↦ funext fun i ↦ i.elim0⟩
      exact ⟨fun _ ↦ (), fun _ ↦ default, fun u ↦ funext (fun i ↦ i.elim0), fun u ↦ by cases u; rfl⟩
  | n + 1, es => by
      exact (Fin.consEquiv (fun i ↦ Fin (es i).Dim)).symm.trans
        ((Equiv.refl _).prodCongr (boundaryOfFnIndex (fun i : Fin n ↦ es i.succ)))

private def boundaryOfFnSample : {n : ℕ} → (es : Fin n → Endpoint D) →
    ((i : Fin n) → Matrix.unitaryGroup (Fin (es i).Dim) ℂ) ≃ BoundarySample (haarListOfFn es)
  | 0, es => by
      haveI : Unique ((i : Fin 0) → Matrix.unitaryGroup (Fin (es i).Dim) ℂ) :=
        ⟨⟨fun i ↦ i.elim0⟩, fun f ↦ funext fun i ↦ i.elim0⟩
      exact ⟨fun _ ↦ (), fun _ ↦ default, fun u ↦ funext (fun i ↦ i.elim0), fun u ↦ by cases u; rfl⟩
  | n + 1, es => by
      exact (Fin.consEquiv (fun i ↦ Matrix.unitaryGroup (Fin (es i).Dim) ℂ)).symm.trans
        ((Equiv.refl _).prodCongr (boundaryOfFnSample (fun i : Fin n ↦ es i.succ)))

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private abbrev cutHaarFamily (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :=
  fun j ↦ c.cutHaarEndpointAt D p hp (c.selectedSiteOrder j)

/-- Reindex the physically augmented endpoint product via the recursive Haar boundary. -/
def cutBoundaryIndexAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :
    c.FamilyRows c.selectedEndpoints D p ≃ BoundaryIndex (c.cutHaarListAt D p hp) :=
  (Equiv.piCongrLeft' (fun v : c.AugmentedSite c.selectedEndpoints ↦ c.EndpointRows v.val D p)
    c.selectedSiteOrder.symm).trans
    ((Equiv.piCongrRight (fun j ↦ c.endpointNumberingAt D p hp (c.selectedSiteOrder j))).trans
      (boundaryOfFnIndex (c.cutHaarFamily (D := D) p hp)))

/-- The actual boundary density after retaining the active endpoint registers
and tracing the unmatched exterior registers. -/
def cutBoundaryDensityAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (A : SiteRows G D p) (U : Finset V) :
    BoundaryMatrix (c.cutHaarListAt D p hp) :=
  (Matrix.partialTraceRight (c.groupedDensity A U c.selectedEndpoints)).submatrix
    (c.cutBoundaryIndexAt (D := D) p hp).symm (c.cutBoundaryIndexAt (D := D) p hp).symm

theorem cutBoundaryDensity_posSemidefAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (A : SiteRows G D p) (U : Finset V) :
    (c.cutBoundaryDensityAt (D := D) p hp A U).PosSemidef := by
  unfold cutBoundaryDensityAt groupedDensity
  exact (((c.augmentedState_posSemidef A U c.selectedEndpoints).submatrix
    (c.augmentedRegisterEquiv c.selectedEndpoints).symm).partialTraceRight).submatrix
    (c.cutBoundaryIndexAt (D := D) p hp).symm

theorem cutBoundaryDensity_traceAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (A : SiteRows G D p) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hn : (c.cutGram A U).trace ≠ 0) :
    (c.cutBoundaryDensityAt (D := D) p hp A U).trace = 1 := by
  unfold cutBoundaryDensityAt groupedDensity
  rw [Matrix.trace_submatrix_equiv (c.cutBoundaryIndexAt (D := D) p hp).symm, Matrix.trace_partialTraceRight,
    Matrix.trace_submatrix_equiv (c.augmentedRegisterEquiv c.selectedEndpoints).symm,
    c.augmentedState_trace A U _ hS hn]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A selected edge belongs to the augmented register of its surviving endpoint. -/
theorem exposedEndpoint_mem_selectedEndpoints (c : Cut G) (e : c.SelectedEdge) :
    (c.exposedEndpoint e.val).val ∈ c.selectedEndpoints := by
  rcases e.property with h | h
  · have hx := (c.valid _ h).2.1
    have he := c.exposedEndpoint_eq_of_incident ⟨e.val.val.val.1, hx⟩ e.val (Or.inl rfl)
    change c.exposedEndpoint e.val = ⟨e.val.val.val.1, hx⟩ at he
    rw [he]
    exact (c.mem_selectedEndpoints _).2 ⟨e.val.val.val.2, h⟩
  · have hx := (c.valid _ h).2.1
    have he := c.exposedEndpoint_eq_of_incident ⟨e.val.val.val.2, hx⟩ e.val (Or.inr rfl)
    change c.exposedEndpoint e.val = ⟨e.val.val.val.2, hx⟩ at he
    rw [he]
    exact (c.mem_selectedEndpoints _).2 ⟨e.val.val.val.1, h⟩

/-- The selected exposed legs partition into the selected legs at each augmented endpoint. -/
def selectedFiberEquiv (c : Cut G) :
    c.SelectedEdge ≃ (v : c.AugmentedSite c.selectedEndpoints) × c.ExposedSelected v.val where
  toFun e := ⟨⟨c.exposedEndpoint e.val, c.exposedEndpoint_mem_selectedEndpoints e⟩,
    ⟨⟨e.val, rfl⟩, e.property⟩⟩
  invFun z := ⟨z.2.val.val, z.2.property⟩
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨⟨v, hv⟩, ⟨⟨e, he⟩, hs⟩⟩ := z
    change c.exposedEndpoint e = v at he
    subst v
    rfl

/-- Numbering the coordinate labels follows the same leg order as the physical
register. -/
def selectedCoordinateNumberingAt (c : Cut G) :
    (c.SelectedEdge → (FrontierTracelessBasis.Direction D)) ≃
      ((v : c.AugmentedSite c.selectedEndpoints) → Fin ((D ^ 2 - 1) ^ (c.profile v.val.val).1)) :=
  (Equiv.arrowCongr c.selectedFiberEquiv (Equiv.refl _)).trans <|
    (Equiv.piCurry (fun _ _ ↦ (FrontierTracelessBasis.Direction D))).trans <|
      Equiv.piCongrRight fun v ↦
        (Equiv.arrowCongr (c.selectedLabelOrder v.val).symm (Equiv.refl _)).trans
          (FrontierTracelessBasis.directionsEquiv D _).symm


private instance (c : Cut G) (v : c.Remaining) (p : ℕ) :
    DecidableEq (c.EndpointRows v D p) :=
  Classical.decEq _

set_option maxHeartbeats 650000 in
/-- Read each independent Haar sample in its native augmented endpoint basis. -/
def boundaryUnitaryFamilyAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (u : BoundarySample (c.cutHaarListAt D p hp)) : c.EndpointUnitaries c.selectedEndpoints D p :=
  let sampled := (boundaryOfFnSample (c.cutHaarFamily (D := D) p hp)).symm u
  let native := (Equiv.piCongrLeft' (fun v : c.AugmentedSite c.selectedEndpoints ↦
    Matrix.unitaryGroup (Fin (c.cutHaarEndpointAt D p hp v).Dim) ℂ) c.selectedSiteOrder.symm).symm sampled
  fun v ↦ ⟨((native v : Matrix _ _ ℂ).submatrix (c.endpointNumberingAt D p hp v)
    (c.endpointNumberingAt D p hp v)), Matrix.submatrix_equiv_mem_unitary.mpr (native v).property⟩

omit [NeZero D] in
private theorem boundaryOfFnAction_entry {n : ℕ} (es : Fin n → Endpoint D)
    (u : BoundarySample (haarListOfFn es)) (a b : (j : Fin n) → Fin (es j).Dim) :
    boundaryAction (haarListOfFn es) u (boundaryOfFnIndex es a) (boundaryOfFnIndex es b) =
      ∏ j, (((boundaryOfFnSample es).symm u j) : Matrix (Fin (es j).Dim) (Fin (es j).Dim) ℂ)
        (a j) (b j) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    change (1 : Matrix Unit Unit ℂ) () () = 1
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change (((u.1 : Matrix (Fin (es 0).Dim) (Fin (es 0).Dim) ℂ) ⊗ₖ
        boundaryAction _ u.2) (a 0, boundaryOfFnIndex (fun j : Fin n ↦ es j.succ) (fun j ↦ a j.succ))
        (b 0, boundaryOfFnIndex (fun j : Fin n ↦ es j.succ) (fun j ↦ b j.succ))) = _
    simp only [Matrix.kronecker_apply]
    rw [ih (fun j : Fin n ↦ es j.succ) u.2 (fun j ↦ a j.succ) (fun j ↦ b j.succ)]
    rfl

set_option maxHeartbeats 650000 in
/-- Joint Haar action is exactly the product of its native endpoint operations. -/
theorem boundaryAction_eq_familyAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (u : BoundarySample (c.cutHaarListAt D p hp)) :
    boundaryAction (c.cutHaarListAt D p hp) u =
      (c.familyMatrix c.selectedEndpoints
        (fun v ↦ (c.boundaryUnitaryFamilyAt (D := D) p hp u v : Matrix _ _ ℂ))).submatrix
        (c.cutBoundaryIndexAt (D := D) p hp).symm (c.cutBoundaryIndexAt (D := D) p hp).symm := by
  ext a b
  let ea := (c.cutBoundaryIndexAt (D := D) p hp).symm a
  let eb := (c.cutBoundaryIndexAt (D := D) p hp).symm b
  have ha : a = c.cutBoundaryIndexAt (D := D) p hp ea := (c.cutBoundaryIndexAt (D := D) p hp).apply_symm_apply a |>.symm
  have hb : b = c.cutBoundaryIndexAt (D := D) p hp eb := (c.cutBoundaryIndexAt (D := D) p hp).apply_symm_apply b |>.symm
  change boundaryAction (c.cutHaarListAt D p hp) u a b =
    (c.familyMatrix c.selectedEndpoints
      (fun v ↦ (c.boundaryUnitaryFamilyAt (D := D) p hp u v : Matrix _ _ ℂ))) ea eb
  rw [ha, hb]
  let as (j : Fin (Fintype.card (c.AugmentedSite c.selectedEndpoints))) :=
    c.endpointNumberingAt D p hp (c.selectedSiteOrder j) (ea (c.selectedSiteOrder j))
  let bs (j : Fin (Fintype.card (c.AugmentedSite c.selectedEndpoints))) :=
    c.endpointNumberingAt D p hp (c.selectedSiteOrder j) (eb (c.selectedSiteOrder j))
  change boundaryAction (c.cutHaarListAt D p hp) u (boundaryOfFnIndex (c.cutHaarFamily (D := D) p hp) as)
    (boundaryOfFnIndex (c.cutHaarFamily (D := D) p hp) bs) = _
  have hi := boundaryOfFnAction_entry (c.cutHaarFamily (D := D) p hp) u as bs
  change boundaryAction (c.cutHaarListAt D p hp) u
    (boundaryOfFnIndex (c.cutHaarFamily (D := D) p hp) as) (boundaryOfFnIndex (c.cutHaarFamily (D := D) p hp) bs) = _ at hi
  rw [hi]
  simp only [familyMatrix, Matrix.of_apply]
  rw [← c.selectedSiteOrder.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let e := Equiv.piCongrLeft' (fun v : c.AugmentedSite c.selectedEndpoints ↦
    Matrix.unitaryGroup (Fin (c.cutHaarEndpointAt D p hp v).Dim) ℂ) c.selectedSiteOrder.symm
  let sampled := (boundaryOfFnSample (c.cutHaarFamily (D := D) p hp)).symm u
  have hn := congrFun (e.apply_symm_apply sampled) j
  change e.symm sampled (c.selectedSiteOrder j) = sampled j at hn
  change (sampled j : Matrix _ _ ℂ) (as j) (bs j) =
    (e.symm sampled (c.selectedSiteOrder j) : Matrix _ _ ℂ) (as j) (bs j)
  rw [hn]


set_option maxHeartbeats 650000 in
/-- Moving an independent Haar family to the actual graph sample conjugates
the numbered augmented boundary exactly by the product Haar action. -/
theorem exists_cutBoundaryDensity_rotateAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (u : BoundarySample (c.cutHaarListAt D p hp)) :
    let L := boundaryAction (c.cutHaarListAt D p hp) u
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      ∀ z, c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows (R z)) U =
        Lᴴ * c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows z) U * L := by
  classical
  let S := c.selectedEndpoints
  let W := c.boundaryUnitaryFamilyAt (D := D) p hp u
  let A := c.familyMatrix S (fun v ↦ (W v : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ))
  let J := (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ)
  let e := (c.cutBoundaryIndexAt (D := D) p hp).symm
  obtain ⟨R, hR, hconj⟩ := c.exists_graph_rotation_for_family U S hS (fun v ↦ star (W v))
  refine ⟨R, hR, fun z ↦ ?_⟩
  have hs : c.familyMatrix S (fun v ↦ ((star (W v)) : Matrix _ _ ℂ)) = Aᴴ := by
    change c.familyMatrix S (fun v ↦ (W v : Matrix (c.EndpointRows v.val D p)
      (c.EndpointRows v.val D p) ℂ)ᴴ) = Aᴴ
    exact (c.familyMatrix_conjTranspose S (fun v ↦ (W v : Matrix (c.EndpointRows v.val D p)
      (c.EndpointRows v.val D p) ℂ))).symm
  have hAt := hconj z
  let As := c.familyMatrix S (fun v ↦ ((star (W v)) :
    Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ))
  change c.groupedDensity (gaussianGraphRows (R z)) U S =
    (As ⊗ₖ J) * c.groupedDensity (gaussianGraphRows z) U S * (As ⊗ₖ J)ᴴ at hAt
  rw [show As = Aᴴ from hs] at hAt
  have hUnit : Jᴴ * J = 1 := by
    dsimp only [J]
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have hpart := Matrix.partialTraceRight_kronecker_conj_of_right_isometry Aᴴ J hUnit
    (c.groupedDensity (gaussianGraphRows z) U S)
  have he := c.boundaryAction_eq_familyAt (D := D) p hp u
  rw [he]
  change (Matrix.partialTraceRight (c.groupedDensity (gaussianGraphRows (R z)) U S)).submatrix e e =
    (A.submatrix e e)ᴴ * (Matrix.partialTraceRight (c.groupedDensity (gaussianGraphRows z) U S)).submatrix e e *
      A.submatrix e e
  rw [hAt, hpart, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  rfl


omit [NeZero D] in
private theorem measurable_cut_amplitude_entry (c : Cut G) (p : ℕ) (U : Finset V)
    (a : c.CutRows D p) (b : c.BoundaryEdge → Fin D) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.cutAmplitude (gaussianGraphRows z) U a b) := by
  simp only [cutAmplitude, Matrix.of_apply]
  refine Finset.measurable_fun_sum _ fun η _ ↦ Finset.measurable_fun_prod _ fun w _ ↦ ?_
  by_cases hw : w.val ∈ U
  · cases ha : a w with
    | inl q =>
      simp only [partialAmplitude, hw, ite_true]
      fun_prop
    | inr q =>
      simp only [partialAmplitude, hw, ite_true]
      exact measurable_const
  · simp only [partialAmplitude, hw, ite_false]
    exact measurable_const

omit [NeZero D] in
private theorem measurable_augmented_gram_entry (c : Cut G) (p : ℕ) (U S : Finset V)
    (a b : (c.BoundaryEdge → Fin D) × c.AugmentedRows S p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.augmentedGram (gaussianGraphRows z) U S a b) := by
  simp only [augmentedGram, Matrix.mul_apply, Matrix.conjTranspose_apply, augmentedAmplitude,
    Matrix.of_apply, Complex.star_def]
  refine Finset.measurable_fun_sum _ fun q _ ↦ ?_
  exact (Complex.continuous_conj.measurable.comp
    (c.measurable_cut_amplitude_entry (D := D) p U _ _)).mul (c.measurable_cut_amplitude_entry (D := D) p U _ _)

theorem measurable_cutBoundaryDensityAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows z) U) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  simp only [cutBoundaryDensityAt, Matrix.submatrix_apply, Matrix.partialTraceRight_apply,
    groupedDensity, augmentedState, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_fun_sum _ fun e _ ↦ ?_
  refine Measurable.mul ?_ (c.measurable_augmented_gram_entry (D := D) p U c.selectedEndpoints _ _)
  apply Measurable.inv
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact (measurable_pi_apply j).comp ((measurable_pi_apply j).comp
    (c.measurable_gaussianCutGram (D := D) (p := p) U))

/-- The initial active-profile bound, with the graph-to-basis trace identity
as its remaining algebraic input. -/
theorem observedProfileEnergy_le_boundaryFactor (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V) (hS : c.selectedEndpoints ⊆ U)
    (hBasis : ∀ A : SiteRows G D p,
      FrontierHaar.boundaryEnergy (c.cutHaarListAt D p hp) (c.cutBoundaryDensityAt (D := D) p hp A U)
        (FrontierHaar.boundaryIdentity (c.cutHaarListAt D p hp)) = c.observedProfileEnergy A U) :
    (∫ z, c.observedProfileEnergy (gaussianGraphRows z) U ∂gaussianGraphLaw G D p) ≤
      boundaryFactor (c.cutHaarListAt D p hp) := by
  let es := c.cutHaarListAt D p hp
  let σ := fun z : gaussianGraphSamples G D p ↦ c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows z) U
  have hσ := c.measurable_cutBoundaryDensityAt (D := D) p hp U
  have hPos : ∀ᵐ z ∂gaussianGraphLaw G D p, (σ z).PosSemidef :=
    ae_of_all _ (fun z ↦ c.cutBoundaryDensity_posSemidefAt (D := D) p hp (gaussianGraphRows z) U)
  have hTrace : ∀ᵐ z ∂gaussianGraphLaw G D p, (σ z).trace = 1 := by
    filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) (p := p) (by omega)] with z hz
    exact c.cutBoundaryDensity_traceAt (D := D) p hp (gaussianGraphRows z) U hS (hz c U)
  choose R hpres hconj using c.exists_cutBoundaryDensity_rotateAt (D := D) p hp U hS
  have hre (z : gaussianGraphSamples G D p) (u : BoundarySample es) :
      boundaryEnergy es (σ z) u = c.observedProfileEnergy (gaussianGraphRows (R u z)) U := by
    rw [boundaryEnergy_eq_conj]
    rw [← hconj u z]
    exact hBasis _
  have hf' : Measurable (fun z : gaussianGraphSamples G D p ↦
      c.observedProfileEnergy (gaussianGraphRows z) U) := by
    simp_rw [← hBasis]
    -- Measurability is supplied by the finite trace coordinates.
    rw [show (fun z : gaussianGraphSamples G D p ↦
        FrontierHaar.boundaryEnergy es (σ z) (FrontierHaar.boundaryIdentity es)) =
      (fun X : FrontierHaar.BoundaryMatrix es ↦
        FrontierHaar.boundaryEnergy es X (FrontierHaar.boundaryIdentity es)) ∘ σ from rfl]
    apply Measurable.comp ?_ hσ
    simp_rw [FrontierHaar.boundaryEnergy_eq_sum_trace]
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact (continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2 |>.measurable
  exact initial_of_boundary_rotation_representation (gaussianGraphLaw G D p) es σ
    (fun z ↦ c.observedProfileEnergy (gaussianGraphRows z) U) R hσ hf' hPos hTrace hpres hre


private def boundaryOfFnDirection : {n : ℕ} → (es : Fin n → Endpoint D) →
    ((i : Fin n) → Fin ((D ^ 2 - 1) ^ (es i).selected)) ≃ BoundaryDirection (haarListOfFn es)
  | 0, _ => ⟨fun _ ↦ (), fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0, fun u ↦ by cases u; rfl⟩
  | n + 1, es => (Fin.consEquiv (fun i ↦ Fin ((D ^ 2 - 1) ^ (es i).selected))).symm.trans
      ((Equiv.refl _).prodCongr (boundaryOfFnDirection (fun i : Fin n ↦ es i.succ)))

/-- Reindex from graph selected products to the list of numbered Haar observables. -/
def cutBoundaryDirectionAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :
    (c.SelectedEdge → (FrontierTracelessBasis.Direction D)) ≃ BoundaryDirection (c.cutHaarListAt D p hp) :=
  c.selectedCoordinateNumberingAt.trans
    ((Equiv.piCongrLeft' (fun v : c.AugmentedSite c.selectedEndpoints ↦
      Fin ((D ^ 2 - 1) ^ (c.profile v.val.val).1)) c.selectedSiteOrder.symm).trans
      (boundaryOfFnDirection (c.cutHaarFamily (D := D) p hp)))

omit [NeZero D] in
private theorem boundaryOfFnObservable_entry {n : ℕ} (es : Fin n → Endpoint D)
    (j : (i : Fin n) → Fin ((D ^ 2 - 1) ^ (es i).selected)) (a b : (i : Fin n) → Fin (es i).Dim) :
    boundaryRotatedObservable (haarListOfFn es) (boundaryIdentity (haarListOfFn es))
      (boundaryOfFnDirection es j) (boundaryOfFnIndex es a) (boundaryOfFnIndex es b) =
      ∏ i, bathLift (es i).bath ((es i).observable (j i)) (a i) (b i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    change (1 : Matrix Unit Unit ℂ) () () = 1
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change (((es 0).rotated (j 0) 1 ⊗ₖ boundaryRotatedObservable _ (boundaryIdentity _)
        (boundaryOfFnDirection (fun i : Fin n ↦ es i.succ) (fun i ↦ j i.succ)))
          (a 0, boundaryOfFnIndex (fun i : Fin n ↦ es i.succ) (fun i ↦ a i.succ))
          (b 0, boundaryOfFnIndex (fun i : Fin n ↦ es i.succ) (fun i ↦ b i.succ))) = _
    simp only [Matrix.kronecker_apply, Endpoint.rotated, OneMemClass.coe_one, star_one,
      Matrix.one_mul, Matrix.mul_one, ih]

/-- The local numbered lifted observable, transported to the native augmented endpoint. -/
def nativeLiftedObservableAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) (j : c.SelectedEdge → (FrontierTracelessBasis.Direction D)) :
    Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ :=
  let e := c.cutHaarEndpointAt D p hp v
  let O := bathLift e.bath (e.observable (c.selectedCoordinateNumberingAt (D := D) j v))
  O.submatrix (c.endpointNumberingAt D p hp v) (c.endpointNumberingAt D p hp v)

set_option maxHeartbeats 650000 in
/-- Numbering the native tensor-product observables gives the exact joint
observable at the identity Haar sample. -/
theorem boundaryObservable_eq_nativeAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (j : c.SelectedEdge → (FrontierTracelessBasis.Direction D)) :
    boundaryRotatedObservable (c.cutHaarListAt D p hp) (boundaryIdentity (c.cutHaarListAt D p hp))
      (c.cutBoundaryDirectionAt (D := D) p hp j) =
      (c.familyMatrix c.selectedEndpoints (fun v ↦ c.nativeLiftedObservableAt (D := D) p hp v j)).submatrix
        (c.cutBoundaryIndexAt (D := D) p hp).symm (c.cutBoundaryIndexAt (D := D) p hp).symm := by
  ext a b
  let ea := (c.cutBoundaryIndexAt (D := D) p hp).symm a
  let eb := (c.cutBoundaryIndexAt (D := D) p hp).symm b
  have ha : a = c.cutBoundaryIndexAt (D := D) p hp ea := (c.cutBoundaryIndexAt (D := D) p hp).apply_symm_apply a |>.symm
  have hb : b = c.cutBoundaryIndexAt (D := D) p hp eb := (c.cutBoundaryIndexAt (D := D) p hp).apply_symm_apply b |>.symm
  change boundaryRotatedObservable (c.cutHaarListAt D p hp) (boundaryIdentity (c.cutHaarListAt D p hp))
    (c.cutBoundaryDirectionAt (D := D) p hp j) a b =
    c.familyMatrix c.selectedEndpoints (fun v ↦ c.nativeLiftedObservableAt (D := D) p hp v j) ea eb
  rw [ha, hb]
  let es := c.cutHaarFamily (D := D) p hp
  let js := fun i ↦ c.selectedCoordinateNumberingAt (D := D) j (c.selectedSiteOrder i)
  let as := fun i ↦ c.endpointNumberingAt D p hp (c.selectedSiteOrder i) (ea (c.selectedSiteOrder i))
  let bs := fun i ↦ c.endpointNumberingAt D p hp (c.selectedSiteOrder i) (eb (c.selectedSiteOrder i))
  have hi := boundaryOfFnObservable_entry es js as bs
  change boundaryRotatedObservable (c.cutHaarListAt D p hp) (boundaryIdentity (c.cutHaarListAt D p hp))
    (c.cutBoundaryDirectionAt (D := D) p hp j) (c.cutBoundaryIndexAt (D := D) p hp ea) (c.cutBoundaryIndexAt (D := D) p hp eb) = _ at hi
  rw [hi]
  simp only [familyMatrix, Matrix.of_apply]
  rw [← c.selectedSiteOrder.prod_comp]
  rfl


abbrev cutBoundaryIndex (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :
    c.FamilyRows c.selectedEndpoints 5 p ≃ BoundaryIndex (c.cutHaarList p hp) :=
  c.cutBoundaryIndexAt (D := 5) p hp

abbrev cutBoundaryDensity (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (A : SiteRows G 5 p) (U : Finset V) :
    BoundaryMatrix (c.cutHaarList p hp) :=
  c.cutBoundaryDensityAt (D := 5) p hp A U

theorem cutBoundaryDensity_posSemidef (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (A : SiteRows G 5 p) (U : Finset V) :
    (c.cutBoundaryDensity p hp A U).PosSemidef :=
  c.cutBoundaryDensity_posSemidefAt (D := 5) p hp A U

theorem cutBoundaryDensity_trace (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (A : SiteRows G 5 p) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hn : (c.cutGram A U).trace ≠ 0) :
    (c.cutBoundaryDensity p hp A U).trace = 1 :=
  c.cutBoundaryDensity_traceAt (D := 5) p hp A U hS hn

abbrev selectedCoordinateNumbering (c : Cut G) :
    (c.SelectedEdge → FrontierFiveBasis.Direction) ≃
      ((v : c.AugmentedSite c.selectedEndpoints) → Fin (24 ^ (c.profile v.val.val).1)) :=
  c.selectedCoordinateNumberingAt (D := 5)

abbrev boundaryUnitaryFamily (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (u : BoundarySample (c.cutHaarList p hp)) : c.EndpointUnitaries c.selectedEndpoints 5 p :=
  c.boundaryUnitaryFamilyAt (D := 5) p hp u

theorem boundaryAction_eq_family (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (u : BoundarySample (c.cutHaarList p hp)) :
    boundaryAction (c.cutHaarList p hp) u =
      (c.familyMatrix c.selectedEndpoints
        (fun v ↦ (c.boundaryUnitaryFamily p hp u v : Matrix _ _ ℂ))).submatrix
        (c.cutBoundaryIndex p hp).symm (c.cutBoundaryIndex p hp).symm :=
  c.boundaryAction_eq_familyAt (D := 5) p hp u

theorem exists_cutBoundaryDensity_rotate (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (u : BoundarySample (c.cutHaarList p hp)) :
    let L := boundaryAction (c.cutHaarList p hp) u
    ∃ R : gaussianGraphSamples G 5 p → gaussianGraphSamples G 5 p,
      MeasurePreserving R (gaussianGraphLaw G 5 p) (gaussianGraphLaw G 5 p) ∧
      ∀ z, c.cutBoundaryDensity p hp (gaussianGraphRows (R z)) U =
        Lᴴ * c.cutBoundaryDensity p hp (gaussianGraphRows z) U * L :=
  c.exists_cutBoundaryDensity_rotateAt (D := 5) p hp U hS u

theorem measurable_cutBoundaryDensity (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G 5 p ↦ c.cutBoundaryDensity p hp (gaussianGraphRows z) U) :=
  c.measurable_cutBoundaryDensityAt (D := 5) p hp U

abbrev cutBoundaryDirection (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :
    (c.SelectedEdge → FrontierFiveBasis.Direction) ≃ BoundaryDirection (c.cutHaarList p hp) :=
  c.cutBoundaryDirectionAt (D := 5) p hp

abbrev nativeLiftedObservable (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) (j : c.SelectedEdge → FrontierFiveBasis.Direction) :
    Matrix (c.EndpointRows v.val 5 p) (c.EndpointRows v.val 5 p) ℂ :=
  c.nativeLiftedObservableAt (D := 5) p hp v j

theorem boundaryObservable_eq_native (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (j : c.SelectedEdge → FrontierFiveBasis.Direction) :
    boundaryRotatedObservable (c.cutHaarList p hp) (boundaryIdentity (c.cutHaarList p hp))
      (c.cutBoundaryDirection p hp j) =
      (c.familyMatrix c.selectedEndpoints (fun v ↦ c.nativeLiftedObservable p hp v j)).submatrix
        (c.cutBoundaryIndex p hp).symm (c.cutBoundaryIndex p hp).symm :=
  c.boundaryObservable_eq_nativeAt (D := 5) p hp j

theorem observedProfileEnergy_le_of_boundary_identity (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (hdegree : ∀ v, G.degree v = 4) (U : Finset V) (hS : c.selectedEndpoints ⊆ U)
    (hBasis : ∀ A : SiteRows G 5 p,
      FrontierHaar.boundaryEnergy (c.cutHaarList p hp) (c.cutBoundaryDensity p hp A U)
        (FrontierHaar.boundaryIdentity (c.cutHaarList p hp)) = c.observedProfileEnergy A U) :
    (∫ z, c.observedProfileEnergy (gaussianGraphRows z) U ∂gaussianGraphLaw G 5 p) ≤
      (c.frontierWeight : ℝ) :=
  (c.observedProfileEnergy_le_boundaryFactor (D := 5) p hp U hS hBasis).trans
    (c.cutHaarList_factor_le p hp hdegree)

end

end PEPSProofs.FrontierFive.Cut
