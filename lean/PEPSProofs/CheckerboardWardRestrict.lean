import PEPSProofs.CheckerboardWardChildSignal

/-! Lift a product readout of a restricted cut to the original cut by
inserting identities on the discarded bonds. -/

open Matrix Finset ManyBody
open scoped Matrix Kronecker Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (Direction observable)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (S : Finset (V × V)) (hs : S ⊆ c.selected)

def cbWardKeptEdge :
    {e : c.SelectedEdge // c.IsSelectedBy S e.val} ≃ (c.restrict S hs).SelectedEdge :=
  Equiv.subtypeSubtypeEquivSubtype fun h ↦
    Or.elim h (fun p ↦ Or.inl (hs p)) (fun p ↦ Or.inr (hs p))

def cbWardExtendLabel (j : (c.restrict S hs).SelectedEdge → Direction 6) (e : c.SelectedEdge) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  if h : c.IsSelectedBy S e.val then observable (j ⟨e.val, h⟩) else 1

set_option maxHeartbeats 800000 in
theorem cbWard_lift_split (j : (c.restrict S hs).SelectedEdge → Direction 6) :
    let s := c.splitSelected (D := 6) S hs
    rectKronecker (cbWardExtendLabel c S hs j) = (indexedObservable j ⊗ₖ
      (1 : Matrix (c.NewlyTraced S → Fin 6) (c.NewlyTraced S → Fin 6) ℂ)).submatrix s s := by
  intro s
  ext i k
  rw [rectKronecker_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    ← Fintype.prod_subtype_mul_prod_subtype (fun e : c.SelectedEdge ↦ c.IsSelectedBy S e.val)]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold indexedObservable
    refine Fintype.prod_equiv (cbWardKeptEdge c S hs) _ _ fun e ↦ ?_
    rw [cbWardExtendLabel, dite_eq_left e.property]
    rfl
  · have he (e : c.NewlyTraced S) : cbWardExtendLabel c S hs j e.val = 1 := dite_eq_right e.property
    simp only [he, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
    rfl

variable {r : ℕ}

theorem cbWard_lift_trace (j : (c.restrict S hs).SelectedEdge → Direction 6)
    (A : SiteRows G 6 r) (U : Finset V) :
    ((c.restrict S hs).selectedState A U * indexedObservable j).trace =
      (c.selectedState A U * rectKronecker (cbWardExtendLabel c S hs j)).trace := by
  let s := c.splitSelected (D := 6) S hs
  rw [c.selectedState_restrict, Matrix.trace_partialTraceRight_mul, cbWard_lift_split,
    ← Matrix.trace_submatrix_equiv s.symm (c.selectedState A U * _),
    ← Matrix.submatrix_mul_equiv _ _ s.symm s.symm s.symm,
    Matrix.submatrix_submatrix]
  simp only [s, Equiv.self_comp_symm, Matrix.submatrix_id_id]

variable (x : V) (hx : x ∉ c.removed)

abbrev cbWardFreshEdge (i : c.FreshEdge x) :=
  ((c.deletionSelectedFreshEquiv x hx).symm i).val

abbrev cbWardOtherEdge (i : c.OtherSelectedEdge x) :=
  ((c.deletionSelectedOtherEquiv x hx).symm i).val

set_option maxHeartbeats 800000 in
theorem cbWard_contact_split (f : (c.fullDeletion x).SelectedEdge → Matrix (Fin 6) (Fin 6) ℂ) :
    let e := c.splitDeletionSelected (D := 6) x hx
    rectKronecker f = (rectKronecker (f ∘ cbWardFreshEdge c x hx) ⊗ₖ
      rectKronecker (f ∘ cbWardOtherEdge c x hx)).submatrix e e := by
  intro e
  ext i k
  rw [rectKronecker_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    rectKronecker_apply, rectKronecker_apply, ← Fintype.prod_subtype_mul_prod_subtype
      (fun b : (c.fullDeletion x).SelectedEdge ↦ Cut.AtVertex x b.val.val)]
  refine congrArg₂ (· * ·) ?_ ?_
  · symm
    exact Fintype.prod_equiv (c.deletionSelectedFreshEquiv x hx).symm _ _ fun _ ↦ rfl
  · symm
    exact Fintype.prod_equiv (c.deletionSelectedOtherEquiv x hx).symm _ _ fun _ ↦ rfl

theorem cbWard_contact_trace (f : (c.fullDeletion x).SelectedEdge → Matrix (Fin 6) (Fin 6) ℂ)
    (A : SiteRows G 6 r) (U : Finset V) :
    ((c.fullDeletion x).selectedState A U * rectKronecker f).trace =
      (c.contactInput x hx A U * (rectKronecker (f ∘ cbWardFreshEdge c x hx) ⊗ₖ
        rectKronecker (f ∘ cbWardOtherEdge c x hx))).trace := by
  let s := c.splitDeletionSelected (D := 6) x hx
  rw [cbWard_contact_split c x hx, ← Matrix.trace_submatrix_equiv s.symm,
    ← Matrix.submatrix_mul_equiv _ _ s.symm s.symm s.symm, Matrix.submatrix_submatrix]
  simp only [s, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rfl

variable (J : Finset V) (keep : Bool)

theorem cbWard_child_subset :
    (c.child x J keep).selected ⊆ (c.fullDeletion x).selected := by
  refine Finset.Subset.trans ?_ (c.child_selected_subset_fullDeletion x J)
  cases keep <;> simp [Cut.child, Cut.eraseRoot]

theorem cbWard_selected_fresh (i : c.FreshEdge x) :
    (c.child x J keep).IsSelected (cbWardFreshEdge c x hx i).val ↔
      i ∈ cbWardFreshMask c x hx J := by
  let a := i.val.val.val.1
  let b := i.val.val.val.2
  have h₁ : (a,b) ∉ c.selected := fun h ↦ i.val.property.2 (c.valid _ h).2.2
  have h₂ : (b,a) ∉ c.selected := fun h ↦ i.val.property.1 (c.valid _ h).2.2
  have hab : a ≠ b := ne_of_lt i.val.val.property.1
  have he : (c.freshEdgeNeighborEquiv x hx i).val = if a = x then b else a := rfl
  have hm := (c.freshEdgeNeighborEquiv x hx i).property
  rw [he] at hm
  change (a,b) ∈ (c.child x J keep).selected ∨ (b,a) ∈ (c.child x J keep).selected ↔ _
  rcases (show a = x ∨ b = x from i.property) with ha | hb
  · have hb : b ≠ x := fun h ↦ hab (ha.trans h.symm)
    simp only [ha, ↓reduceIte] at hm
    rw [ha] at h₂
    cases keep <;> simp [Cut.child, Cut.eraseRoot, cbWardFreshMask, he, ha, h₂, Ne.symm hb, hm]
  · have ha : a ≠ x := fun h ↦ hab (h.trans hb.symm)
    simp only [ha, ↓reduceIte] at hm
    rw [hb] at h₁
    cases keep <;> simp [Cut.child, Cut.eraseRoot, cbWardFreshMask, he, hb, h₁, ha, Ne.symm ha, hm]

theorem cbWard_selected_other (i : c.OtherSelectedEdge x) :
    (c.child x J keep).IsSelected (cbWardOtherEdge c x hx i).val ↔ keep = true := by
  let a := i.val.val.val.val.1
  let b := i.val.val.val.val.2
  have ha : a ≠ x := fun h ↦ i.val.property (Or.inl h)
  have hb : b ≠ x := fun h ↦ i.val.property (Or.inr h)
  have he : (a,b) ∈ c.selected ∨ (b,a) ∈ c.selected := i.property
  change (a,b) ∈ (c.child x J keep).selected ∨ (b,a) ∈ (c.child x J keep).selected ↔ _
  cases keep <;> simp [Cut.child, Cut.eraseRoot, ha, hb, Ne.symm ha, Ne.symm hb, he]

def cbWardSplitEdge : c.FreshEdge x ⊕ c.OtherSelectedEdge x ≃ (c.fullDeletion x).SelectedEdge :=
  (Equiv.sumCongr (c.deletionSelectedFreshEquiv x hx).symm
    (c.deletionSelectedOtherEquiv x hx).symm).trans
      (Equiv.sumCompl fun e : (c.fullDeletion x).SelectedEdge ↦ Cut.AtVertex x e.val.val)

def cbWardChosenEdge :
    (↥(cbWardFreshMask c x hx J) ⊕ {_i : c.OtherSelectedEdge x // keep = true}) ≃
      (c.child x J keep).SelectedEdge := by
  let P (e : (c.fullDeletion x).SelectedEdge) := (c.child x J keep).IsSelected e.val
  let f := cbWardSplitEdge c x hx
  let k := cbWardKeptEdge (c.fullDeletion x) _ (cbWard_child_subset c x J keep)
  let h : {i // P (f i)} ≃ {e // P e} := f.subtypeEquiv fun _ ↦ Iff.rfl
  let l := (Equiv.refl (c.FreshEdge x)).subtypeEquiv
    (p := fun i ↦ i ∈ cbWardFreshMask c x hx J) (q := fun i ↦ P (f (.inl i)))
    fun i ↦ (cbWard_selected_fresh c x hx J keep i).symm
  let r := (Equiv.refl (c.OtherSelectedEdge x)).subtypeEquiv
    (p := fun _ ↦ keep = true) (q := fun i ↦ P (f (.inr i)))
    fun i ↦ (cbWard_selected_other c x hx J keep i).symm
  exact (Equiv.sumCongr l r).trans (Equiv.subtypeSum.symm.trans (h.trans k))

def cbWardOldLabels :
    ({_i : c.OtherSelectedEdge x // keep = true} → Direction 6) ≃ CbWardProbeIndex c x keep := by
  cases keep
  · exact { toFun := fun _ ↦ PUnit.unit
            invFun := fun _ i ↦ Bool.false_ne_true i.property |>.elim
            left_inv := fun _ ↦ funext fun i ↦ (Bool.false_ne_true i.property).elim
            right_inv := fun _ ↦ rfl }
  · exact { toFun := fun j i ↦ j ⟨i, rfl⟩
            invFun := fun j i ↦ j i.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }

def cbWardChosenLabels : ((c.child x J keep).SelectedEdge → Direction 6) ≃
    (cbWardFreshMask c x hx J → Direction 6) × CbWardProbeIndex c x keep :=
  ((cbWardChosenEdge c x hx J keep).symm.arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
      (cbWardOldLabels c x keep)))

abbrev cbWardChildLift (j : (c.child x J keep).SelectedEdge → Direction 6) :=
  cbWardExtendLabel (c.fullDeletion x) _ (cbWard_child_subset c x J keep) j

set_option maxHeartbeats 650000 in
theorem cbWard_lift_fresh (j : (c.child x J keep).SelectedEdge → Direction 6) :
    cbWardChildLift c x J keep j ∘ cbWardFreshEdge c x hx =
      cbWardLegLabel (cbWardFreshMask c x hx J) (cbWardChosenLabels c x hx J keep j).1 := by
  funext i
  simp only [Function.comp_apply, cbWardChildLift, cbWardExtendLabel, cbWardLegLabel]
  by_cases h : i ∈ cbWardFreshMask c x hx J
  · rw [dite_eq_left h, dite_eq_left ((cbWard_selected_fresh c x hx J keep i).mpr h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (mt (cbWard_selected_fresh c x hx J keep i).mp h)]

set_option maxHeartbeats 650000 in
theorem cbWard_lift_other (j : (c.child x J keep).SelectedEdge → Direction 6) :
    rectKronecker (cbWardChildLift c x J keep j ∘ cbWardOtherEdge c x hx) =
      cbWardOldProbe c x keep (cbWardChosenLabels c x hx J keep j).2 := by
  cases keep
  · have h (i : c.OtherSelectedEdge x) :
        cbWardChildLift c x J false j (cbWardOtherEdge c x hx i) = 1 :=
      dite_eq_right (mt (cbWard_selected_other c x hx J false i).mp Bool.false_ne_true)
    ext a b
    simp only [rectKronecker_apply, Function.comp_apply, h, cbWardOldProbe, Matrix.one_apply,
      Fintype.prod_boole, ← funext_iff]
  · ext a b
    rw [rectKronecker_apply]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, cbWardChildLift, cbWardExtendLabel]
    rw [dite_eq_left ((cbWard_selected_other c x hx J true i).mpr rfl)]
    rfl

set_option maxHeartbeats 800000 in
theorem cbWard_child_pairing (j : (c.child x J keep).SelectedEdge → Direction 6)
    (A : SiteRows G 6 r) (U : Finset V) :
    let labels := cbWardChosenLabels c x hx J keep j
    ((c.child x J keep).selectedState A U * (c.child x J keep).selectedProduct j).trace =
      (c.contactInput x hx A U * (rectKronecker (cbWardLegLabel (cbWardFreshMask c x hx J)
        labels.1) ⊗ₖ cbWardOldProbe c x keep labels.2)).trace := by
  have h := cbWard_lift_trace (c.fullDeletion x) _ (cbWard_child_subset c x J keep) j A U
  rw [cbWard_contact_trace c x hx] at h
  intro labels
  unfold labels
  rw [← cbWard_lift_fresh, ← cbWard_lift_other]
  exact h

theorem cbWard_spin_one {L : Type*} [Fintype L] [DecidableEq L] (M : HigherWard.Op L r) :
    cbWardSpin 1 M = M := by
  have h : rectKronecker (fun _ : L ↦ (1 : Matrix (HigherWard.White r) (HigherWard.White r) ℂ)) = 1 := by
    ext a b
    simp only [rectKronecker_apply, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
  have hone : (1 : Matrix.unitaryGroup (HigherWard.White r) ℂ).val = 1 := rfl
  simp only [cbWardSpin, Pi.one_apply, star_one, hone, h, one_mul, mul_one]

set_option maxHeartbeats 1000000 in
/-- Before turning the white unitaries, the squared signal is exactly
the observed error of the child. This includes the empty spectator. -/
theorem cbWard_child_observed (A : SiteRows G 6 r) (U B : Finset V)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B) :
    cbWardChildError c x hx A U B keep J 1 = (c.child x J keep).observedErrorAt A B U := by
  let : DecidableEq ↥(cbWardFreshMask c x hx J) := Subtype.instDecidableEq
  simp only [cbWardChildError, cbWardWhiteError, cbWard_spin_one,
    cbWard_child_signal_energy c x hx A U B _ hU hB, Cut.observedErrorAt]
  rw [sum_comm, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (cbWardChosenLabels c x hx J keep) _ _ fun j ↦ ?_
  rw [← cbWard_mask_trace, ← Cut.trace_tensor_observable, sub_mul, Matrix.trace_sub,
    sub_mul, Matrix.trace_sub, cbWard_child_pairing c x hx, cbWard_child_pairing c x hx]

theorem cbWard_child_purity_one (A : SiteRows G 6 r) (U : Finset V)
    (hU : c.freshNeighbors x ⊆ U) :
    cbWardWhitePurity (cbWardChildDensity c x hx A U) 1 = ‖cbWardInput c x hx A U‖ ^ 2 := by
  rw [cbWardWhitePurity, cbWard_spin_one, cbWard_child_purity c x hx A hU]

section Sample

variable {V' : Type} [Fintype V'] [LinearOrder V'] {G' : SimpleGraph V'} [DecidableRel G'.Adj]
  (d : Cut G') (v : V') (hv : v ∉ d.removed) (H U B : Finset V')
  (k : Bool) (T : Finset V') (h : H → Fin r) (z : gaussianGraphSamples G' 6 r)

def cbWardRotatedComponent (W : HigherWard.Rotations (d.FreshEdge v) r) :=
  bornTiltWeight (gaussianGraphRows z) H (U \ (d.fullDeletion v).removed) h *
    cbWardChildError d v hv (bornDefectRows (gaussianGraphRows z) H h) U B k T W

theorem cbWard_rotated_component_one (hU : d.freshNeighbors v ⊆ U)
    (hB : d.freshNeighbors v ⊆ B) :
    cbWardRotatedComponent d v hv H U B k T h z 1 = cbWardComponent d v H U B k T h z := by
  rw [cbWardRotatedComponent, cbWard_child_observed d v hv T k _ U B hU hB]
  rfl

open MeasureTheory in
theorem cbWard_rotated_component_bound (hr : 1 < r) (hT : T ⊆ d.freshNeighbors v)
    (h3 : (d.freshNeighbors v).card = 3) {P₀ : Finset V'} (hp : d.freshNeighbors v ⊆ P₀)
    (A : SiteRows G' 6 r) (ht : ((d.fullDeletion v).cutGram A P₀).trace ≠ 0) :
    let μ := cbWardHaar (d.FreshEdge v) (HigherWard.White r)
    let P := cbWardWhitePurity (cbWardChildDensity d v hv A P₀)
    let X := cbWardRotatedComponent d v hv H U B k T h z
    (∫ W, P W * X W ∂μ) ≤ cbWardRowPrice r false T.card * ∫ W, X W ∂μ ∧
    (∫ W, P W ^ 2 * X W ∂μ) ≤ cbWardRowPrice r true T.card * ∫ W, X W ∂μ := by
  exact cbWard_child_rotation_bound d v hv (bornDefectRows (gaussianGraphRows z) H h) U B hr k
    hT h3 A hp ht (bornTiltWeight_nonneg _ _ _ _)

end Sample

end PEPSProofs.ReadoutBorn
