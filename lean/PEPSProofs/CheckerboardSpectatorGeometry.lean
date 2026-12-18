import PEPSProofs.CheckerboardSignedCavityBridge
import PEPSProofs.FrontierInitialIndex
import PEPSProofs.FrontierSpectatorRotation

/-! Numbering and rotating the original spectator endpoints across a deletion. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierHaar (BoundaryIndex BoundarySample boundaryAction)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Keep the two original cut sets and remove just the root's selected legs
from the selected register. The other selected endpoints are the spectators. -/
def checkerboardSpectatorCut (c : Cut G) (x : V) : Cut G :=
  c.restrict (c.selected.filter fun e ↦ e.1 ≠ x) (Finset.filter_subset _ _)

omit [Fintype V] [DecidableRel G.Adj] in
/-- The retained spectator group contains exactly the selected endpoints
other than the root. -/
theorem checkerboardSpectatorCut_endpoints (c : Cut G) (x : V) :
    (checkerboardSpectatorCut c x).selectedEndpoints = c.selectedEndpoints.erase x := by
  ext v
  simp only [Cut.mem_selectedEndpoints, checkerboardSpectatorCut, Cut.restrict, Finset.mem_filter,
    Finset.mem_erase]
  constructor
  · rintro ⟨w, hw, hne⟩
    exact ⟨hne, w, hw⟩
  · rintro ⟨hne, w, hw⟩
    exact ⟨w, hw, hne⟩

/-- Removing the root's labels leaves both the selected and bath counts at
every other endpoint unchanged. -/
theorem checkerboardSpectatorCut_profile (c : Cut G) (x v : V) (hv : v ≠ x) :
    (checkerboardSpectatorCut c x).profile v = c.profile v := by
  have hSel : (checkerboardSpectatorCut c x).selectedAt v = c.selectedAt v := by
    ext w
    simp [Cut.mem_selectedAt, checkerboardSpectatorCut, Cut.restrict, hv]
  simp only [Cut.profile, hSel]
  rfl

/-- At an unprojected spectator the numbered input register is precisely
its original physical rows and its originally exposed virtual rows. -/
def checkerboardSpectatorProductIndex (c : Cut G) (x : V) [NeZero D] (hp : 2 ≤ p) :
    let r := checkerboardSpectatorCut c x
    r.FamilyRows r.selectedEndpoints D p ≃ BoundaryIndex (r.cutHaarListAt D p hp) :=
  (checkerboardSpectatorCut c x).cutBoundaryIndexAt p hp

private theorem checkerboardRotateGraphSeries_off (d : Cut G) (S : Finset V) (x : V) (hx : x ∉ S)
    (as : d.EndpointOperations S D p) (z : gaussianGraphSamples G D p) :
    d.rotateGraphSeries S as z x = z x := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hne : x ≠ a.1.val.val := fun h ↦ hx (h.symm ▸ a.1.property)
    change d.rotateGraphEndpoint a.1.val a.2 (d.rotateGraphSeries S as z) x = _
    rw [show d.rotateGraphEndpoint a.1.val a.2 (d.rotateGraphSeries S as z) x =
      d.rotateGraphSeries S as z x from
        splitFreshVertex_symm_off_root _ _ ⟨x, hne⟩]
    exact ih

/-- Lift each original rotation to the child endpoint, acting as the
identity on just the newly exposed labels that point back to the root. -/
def checkerboardSpectatorLiftFamily (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (W : let r := checkerboardSpectatorCut c x
      r.EndpointUnitaries r.selectedEndpoints D p) :
    (c.fullDeletion x).EndpointUnitaries (checkerboardSpectatorCut c x).selectedEndpoints D p := by
  classical
  let d := c.fullDeletion x
  intro v
  let w := c.beforeDeletion d x rfl v.val
  exact c.spectatorLiftUnitary d x hx rfl v.val (W ⟨w, v.property⟩)

/-- A single sample map realizes all original spectator rotations in the
actual child grouped matrix, for every activity set that keeps the spectator
endpoints active. The map preserves the whole Gaussian law and fixes the
entire fresh tensor at the root. -/
theorem checkerboardSpectatorHaarGraphMap (c : Cut G) (x : V) (hx : x ∉ c.removed)
    [NeZero D] (hp : 2 ≤ p) (u : BoundarySample ((checkerboardSpectatorCut c x).cutHaarListAt D p hp)) :
    let r := checkerboardSpectatorCut c x
    let d := c.fullDeletion x
    let S := r.selectedEndpoints
    let W := r.boundaryUnitaryFamilyAt p hp u
    let L := d.familyMatrix S (fun v ↦ ((checkerboardSpectatorLiftFamily c x hx W v) : Matrix _ _ ℂ)) ⊗ₖ
      (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      (∀ z, R z x = z x) ∧
      ∀ U, S ⊆ U → ∀ z, d.groupedDensity (gaussianGraphRows (R z)) U S =
        L * d.groupedDensity (gaussianGraphRows z) U S * Lᴴ := by
  classical
  intro r d S W L
  obtain ⟨as, has⟩ := d.exists_series_action_eq_family S (checkerboardSpectatorLiftFamily c x hx W)
  have hxS : x ∉ S := by simp [S, r, checkerboardSpectatorCut_endpoints]
  refine ⟨d.rotateGraphSeries S as, d.rotateGraphSeries_measurePreserving S as,
    checkerboardRotateGraphSeries_off d S x hxS as, ?_⟩
  intro U hS z
  have h := d.groupedDensity_rotateSeries U S hS as z
  dsimp only at h
  rw [has] at h
  exact h

private abbrev checkerboardSpectatorEndpointEquiv (c : Cut G) (x : V) :
    let r := checkerboardSpectatorCut c x
    (c.fullDeletion x).AugmentedSite r.selectedEndpoints ≃ r.AugmentedSite r.selectedEndpoints := by
  let r := checkerboardSpectatorCut c x
  let d := c.fullDeletion x
  refine ⟨fun v ↦ ⟨c.beforeDeletion d x rfl v.val, v.property⟩, ?_, ?_, ?_⟩
  · intro v
    have hv' : v.val.val ∈ c.selectedEndpoints.erase x := by
      simpa only [r, checkerboardSpectatorCut_endpoints] using v.property
    have hv : v.val.val ≠ x := (Finset.mem_erase.mp hv').1
    have hvRemoved : v.val.val ∉ c.removed := v.val.property
    exact ⟨⟨v.val.val, by change v.val.val ∉ insert x c.removed; simp [hv, hvRemoved]⟩, v.property⟩
  · intro v
    rfl
  · intro v
    rfl

/-- The fresh labels newly exposed at spectator endpoints, grouped by those
endpoints, without any of the old physical or exposed virtual row labels. -/
abbrev checkerboardSpectatorMovedLabels (c : Cut G) (x : V) (D : ℕ) :=
  (v : (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) →
    c.MovedAt (c.fullDeletion x) x rfl v.val → Fin D

/-- The child's indexed spectator rows split into the entire original Haar
endpoint product and the separate untouched fresh labels. -/
def checkerboardSpectatorChildProductIndex (c : Cut G) (x : V) (hx : x ∉ c.removed)
    [NeZero D] (hp : 2 ≤ p) :
    let r := checkerboardSpectatorCut c x
    (c.fullDeletion x).FamilyRows r.selectedEndpoints D p ≃
      BoundaryIndex (r.cutHaarListAt D p hp) × checkerboardSpectatorMovedLabels c x D := by
  classical
  let r := checkerboardSpectatorCut c x
  let d := c.fullDeletion x
  let S := r.selectedEndpoints
  let ev := checkerboardSpectatorEndpointEquiv c x
  let Old (v : d.AugmentedSite S) := r.EndpointRows (ev v).val D p
  let New (v : d.AugmentedSite S) := c.MovedAt d x rfl v.val → Fin D
  let eLocal : (v : d.AugmentedSite S) → d.EndpointRows v.val D p ≃ Old v × New v :=
    fun v ↦ by
      change d.EndpointRows v.val D p ≃ c.EndpointRows (c.beforeDeletion d x rfl v.val) D p × New v
      exact c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val
  let eProd : ((v : d.AugmentedSite S) → Old v × New v) ≃
      ((v : d.AugmentedSite S) → Old v) × checkerboardSpectatorMovedLabels c x D :=
    ⟨fun f ↦ (fun v ↦ (f v).1, fun v ↦ (f v).2), fun q v ↦ (q.1 v, q.2 v),
      fun f ↦ funext fun v ↦ Prod.eta (f v), fun _ ↦ rfl⟩
  let eOld : ((v : d.AugmentedSite S) → Old v) ≃ r.FamilyRows S D p :=
    (Equiv.piCongrLeft' (fun v : r.AugmentedSite S ↦ r.EndpointRows v.val D p) ev.symm).symm
  exact (Equiv.piCongrRight eLocal).trans (eProd.trans
    ((eOld.trans (checkerboardSpectatorProductIndex c x hp)).prodCongr (Equiv.refl _)))

set_option maxHeartbeats 900000 in
/-- The actual child family acts by the original product Haar rotation
on the spectator endpoint register and by the identity on its fresh legs. -/
theorem checkerboardSpectatorLiftFamily_eq_boundaryAction (c : Cut G) (x : V) (hx : x ∉ c.removed)
    [NeZero D] (hp : 2 ≤ p) (u : BoundarySample ((checkerboardSpectatorCut c x).cutHaarListAt D p hp)) :
    let r := checkerboardSpectatorCut c x
    let d := c.fullDeletion x
    let S := r.selectedEndpoints
    let e := checkerboardSpectatorChildProductIndex c x hx hp
    let W := r.boundaryUnitaryFamilyAt p hp u
    (d.familyMatrix S (fun v ↦ ((checkerboardSpectatorLiftFamily c x hx W v) : Matrix _ _ ℂ))).submatrix
      e.symm e.symm = boundaryAction (r.cutHaarListAt D p hp) u ⊗ₖ
        (1 : Matrix (checkerboardSpectatorMovedLabels c x D) (checkerboardSpectatorMovedLabels c x D) ℂ) := by
  classical
  intro r d S e W
  let ev := checkerboardSpectatorEndpointEquiv c x
  let oldIndex := checkerboardSpectatorProductIndex (D := D) c x hp
  have hIdx (q : BoundaryIndex (r.cutHaarListAt D p hp) × checkerboardSpectatorMovedLabels c x D)
      (v : d.AugmentedSite S) :
      c.spectatorChildRows d x hx rfl v.val (e.symm q v) = (oldIndex.symm q.1 (ev v), q.2 v) := by
    change c.spectatorChildRows d x hx rfl v.val
      ((c.spectatorChildRows d x hx rfl v.val).symm (oldIndex.symm q.1 (ev v), q.2 v)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hLift (v : d.AugmentedSite S) :
      (checkerboardSpectatorLiftFamily c x hx W v : Matrix _ _ ℂ) =
        c.spectatorLift d x hx rfl v.val (W (ev v)).val :=
    c.spectatorLiftUnitary_val d x hx rfl v.val (W (ev v))
  rw [r.boundaryAction_eq_familyAt p hp u]
  apply Matrix.ext
  intro a b
  have hEntry (v : d.AugmentedSite S) :
      (checkerboardSpectatorLiftFamily c x hx W v).val (e.symm a v) (e.symm b v) =
        (W (ev v)).val (oldIndex.symm a.1 (ev v)) (oldIndex.symm b.1 (ev v)) *
          (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ)
            (a.2 v) (b.2 v) := by
    rw [hLift v]
    change ((W (ev v)).val ⊗ₖ (1 : Matrix (c.MovedAt d x rfl v.val → Fin D)
      (c.MovedAt d x rfl v.val → Fin D) ℂ))
        (c.spectatorChildRows d x hx rfl v.val (e.symm a v))
        (c.spectatorChildRows d x hx rfl v.val (e.symm b v)) = _
    rw [hIdx a v, hIdx b v]
    rfl
  change (∏ v : d.AugmentedSite S,
      (checkerboardSpectatorLiftFamily c x hx W v).val (e.symm a v) (e.symm b v)) =
    (∏ v : r.AugmentedSite S, (W v).val (oldIndex.symm a.1 v) (oldIndex.symm b.1 v)) *
      (1 : Matrix (checkerboardSpectatorMovedLabels c x D) (checkerboardSpectatorMovedLabels c x D) ℂ) a.2 b.2
  simp_rw [hEntry]
  rw [Finset.prod_mul_distrib]
  have hW : (∏ v : d.AugmentedSite S, (W (ev v)).val (oldIndex.symm a.1 (ev v)) (oldIndex.symm b.1 (ev v))) =
      ∏ v : r.AugmentedSite S, (W v).val (oldIndex.symm a.1 v) (oldIndex.symm b.1 v) :=
    ev.prod_comp (fun v : r.AugmentedSite S ↦
      (W v).val (oldIndex.symm a.1 v) (oldIndex.symm b.1 v))
  rw [hW]
  have hOne : (∏ v : d.AugmentedSite S,
      (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ) (a.2 v) (b.2 v)) =
      (1 : Matrix (checkerboardSpectatorMovedLabels c x D) (checkerboardSpectatorMovedLabels c x D) ℂ) a.2 b.2 := by
    by_cases hab : a.2 = b.2
    · simp [Matrix.one_apply, hab]
    · obtain ⟨v, hv⟩ : ∃ v, a.2 v ≠ b.2 v := by
        by_contra! h
        exact hab (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Matrix.one_apply, ite_eq_right hv]),
        Matrix.one_apply, ite_eq_right hab]
  rw [hOne]

section Sharp

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Extend the rotation on a single selected physical row to a unitary on
the original sample, acting as the identity on every other physical slice. -/
def checkerboardSharpSliceUnitary (s : Fin p) (W : Matrix.unitaryGroup R ℂ) :
    Matrix.unitaryGroup (Fin p × R) ℂ := by
  let B (a : Fin p) : Matrix R R ℂ := if a = s then W.val else 1
  refine ⟨(Matrix.blockDiagonal B).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _),
    Matrix.submatrix_equiv_mem_unitary.mpr ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext a
  change B a * (B a)ᴴ = 1
  by_cases ha : a = s
  · simpa only [B, ite_eq_left ha, ← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.prop
  · simp [B, ha]

/-- The selected output row only sees the selected input block. -/
theorem checkerboardSharpSliceUnitary_selected (s t : Fin p) (W : Matrix.unitaryGroup R ℂ) (i j : R) :
    (checkerboardSharpSliceUnitary s W).val (s, i) (t, j) = if t = s then W.val i j else 0 := by
  by_cases h : t = s
  · subst t
    simp [checkerboardSharpSliceUnitary, Matrix.blockDiagonal_apply]
  · simp [checkerboardSharpSliceUnitary, Matrix.blockDiagonal_apply, h, Ne.symm h]

end Sharp

/-- A sharp-site rotation of the original draw commutes with making the
Born history. On the replicated output it rotates the retained row register
once, identically in all copies of the redundant physical label. -/
theorem checkerboardBornDefectRows_rotateSharpSlice (c : Cut G) (v : c.Remaining)
    (A : SiteRows G D p) (H : Finset V) (h : H → Fin p) (hv : v.val ∈ H)
    (W : Matrix.unitaryGroup (c.ExposedAt v → Fin D) ℂ) :
    bornDefectRows (c.rotatedEndpointRows v (checkerboardSharpSliceUnitary (h ⟨v.val, hv⟩) W).val A) H h =
      c.rotatedEndpointRows v ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ W.val) (bornDefectRows A H h) := by
  classical
  funext w s i
  by_cases hw : w = v.val
  · subst w
    simp only [bornDefectRows, dite_eq_left hv, Cut.rotatedEndpointRows, Function.update_self]
    let s₀ := h ⟨v.val, hv⟩
    let r₀ := (c.localIndexEquiv v i).2
    let j (r : c.ExposedAt v → Fin D) := (c.localIndexEquiv v).symm ((c.localIndexEquiv v i).1, r)
    change (∑ q : Fin p × (c.ExposedAt v → Fin D),
      conj ((checkerboardSharpSliceUnitary s₀ W).val (s₀, r₀) q) * A v.val q.1 (j q.2)) =
      ∑ q : Fin p × (c.ExposedAt v → Fin D),
        conj (((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ W.val) (s, r₀) q) * A v.val s₀ (j q.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc
      _ = ∑ r : c.ExposedAt v → Fin D, conj (W.val r₀ r) * A v.val s₀ (j r) := by
        rw [Finset.sum_eq_single s₀]
        · apply Finset.sum_congr rfl
          intro r _
          rw [checkerboardSharpSliceUnitary_selected, ite_eq_left rfl]
        · intro t _ ht
          apply Finset.sum_eq_zero
          intro r _
          rw [checkerboardSharpSliceUnitary_selected, ite_eq_right ht, map_zero, zero_mul]
        · simp
      _ = _ := by
        symm
        rw [Finset.sum_eq_single s]
        · apply Finset.sum_congr rfl
          intro r _
          change conj (((if s = s then 1 else 0) : ℂ) * W.val r₀ r) * A v.val s₀ (j r) = _
          rw [ite_eq_left rfl, one_mul]
        · intro t _ ht
          apply Finset.sum_eq_zero
          intro r _
          change conj (((if s = t then 1 else 0) : ℂ) * W.val r₀ r) * A v.val s₀ (j r) = _
          rw [ite_eq_right (Ne.symm ht), zero_mul, map_zero, zero_mul]
        · simp
  · simp only [bornDefectRows, Cut.rotatedEndpointRows, Function.update_of_ne hw]

/-- The one-dimensional physical factor of the repeated-row convention. -/
def checkerboardRepeatedPhysicalProjection (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  fun _ _ ↦ (p : ℂ)⁻¹

/-- The repeated physical factor is the outer product of the constant
unit vector, with the same normalization used by the graph amplitudes. -/
theorem checkerboardRepeatedPhysicalProjection_eq_outer :
    checkerboardRepeatedPhysicalProjection p =
      vecMulVec (fun _ : Fin p ↦ (((Real.sqrt p)⁻¹ : ℝ) : ℂ))
        (fun _ : Fin p ↦ (((Real.sqrt p)⁻¹ : ℝ) : ℂ)) := by
  apply Matrix.ext
  intro i j
  change (p : ℂ)⁻¹ = (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- A matrix constant along both repeated physical indices is a rank-one
physical factor tensor the exact reduced matrix used after compression. -/
theorem checkerboardRepeatedPhysical_rankOne {J : Type*} [Fintype J] [NeZero p]
    (B : Matrix (Fin p × J) (Fin p × J) ℂ)
    (hB : ∀ (s t : Fin p) (i j : J), B (s, i) (t, j) = B (0, i) (0, j)) :
    B = checkerboardRepeatedPhysicalProjection p ⊗ₖ partialTraceLeft B := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  apply Matrix.ext
  rintro ⟨s, i⟩ ⟨t, j⟩
  simp only [Matrix.kronecker_apply, checkerboardRepeatedPhysicalProjection, Matrix.partialTraceLeft_apply, hB,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

set_option maxHeartbeats 600000 in
/-- A sharp outcome makes every repeated physical copy equal in the actual
augmented amplitude, before making or normalizing its Gram. -/
theorem checkerboardAugmentedAmplitude_updateBornPhysical (c : Cut G) (A : SiteRows G D p)
    (H U S : Finset V) (h : H → Fin p) (v : c.AugmentedSite S) (hv : v.val.val ∈ H)
    (σ : c.TracedRows S D p) (b : c.BoundaryEdge → Fin D)
    (a : c.AugmentedRows S p) (s : Fin p) :
    c.augmentedAmplitude (bornDefectRows A H h) U S σ (b, Function.update a v s) =
      c.augmentedAmplitude (bornDefectRows A H h) U S σ (b, a) := by
  classical
  simp only [Cut.augmentedAmplitude, Matrix.of_apply, Cut.cutAmplitude]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
  have hσ (a' : c.AugmentedRows S p) : (c.splitRows S).symm (c.physicalIntoMixed S a', σ) w =
      if hw : w.val ∈ S then Sum.inl (a' ⟨w, hw⟩) else σ ⟨w, hw⟩ := by
    simp only [Cut.splitRows, Equiv.piEquivPiSubtypeProd_symm_apply]
    split <;> rfl
  rw [hσ, hσ]
  by_cases hw : w.val ∈ S
  · simp only [dite_eq_left hw]
    by_cases he : (⟨w, hw⟩ : c.AugmentedSite S) = v
    · have he' : w = v.val := congrArg Subtype.val he
      subst w
      simp [partialAmplitude, bornDefectRows, hv]
    · simp only [Function.update_of_ne he]
  · simp only [dite_eq_right hw]

/-- The actual normalized augmented state is independent of each redundant
physical label at an already projected spectator. -/
theorem checkerboardAugmentedState_updateBornPhysical (c : Cut G) (A : SiteRows G D p)
    (H U S : Finset V) (h : H → Fin p) (v : c.AugmentedSite S) (hv : v.val.val ∈ H)
    (a b : (c.BoundaryEdge → Fin D) × c.AugmentedRows S p) (s t : Fin p) :
    c.augmentedState (bornDefectRows A H h) U S
      (a.1, Function.update a.2 v s) (b.1, Function.update b.2 v t) =
      c.augmentedState (bornDefectRows A H h) U S a b := by
  classical
  simp only [Cut.augmentedState, Matrix.smul_apply, Cut.augmentedGram, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp_rw [checkerboardAugmentedAmplitude_updateBornPhysical c A H U S h v hv]

end PEPSProofs.ReadoutBorn
