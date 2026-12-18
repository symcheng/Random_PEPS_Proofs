import PEPSProofs.LowCornerPurityChild

/-! Lift a product readout of a restricted cut to the original cut by
inserting identities on the discarded bonds. -/

open Matrix Finset ManyBody PEPSProofs.ReadoutBorn
open scoped Matrix Kronecker Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (Direction observable)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} (c : Cut G) (S : Finset (V × V)) (hs : S ⊆ c.selected)

def keptEdge :
    {e : c.SelectedEdge // c.IsSelectedBy S e.val} ≃ (c.restrict S hs).SelectedEdge :=
  Equiv.subtypeSubtypeEquivSubtype fun h ↦
    Or.elim h (fun p ↦ Or.inl (hs p)) (fun p ↦ Or.inr (hs p))

def extendLabel (j : (c.restrict S hs).SelectedEdge → Direction D) (e : c.SelectedEdge) :
    Matrix (Fin D) (Fin D) ℂ :=
  if h : c.IsSelectedBy S e.val then observable (j ⟨e.val, h⟩) else 1

set_option maxHeartbeats 800000 in
theorem lift_split (j : (c.restrict S hs).SelectedEdge → Direction D) :
    let s := c.splitSelected (D := D) S hs
    rectKronecker (extendLabel c S hs j) = (indexedObservable j ⊗ₖ
      (1 : Matrix (c.NewlyTraced S → Fin D) (c.NewlyTraced S → Fin D) ℂ)).submatrix s s := by
  intro s
  ext i k
  rw [rectKronecker_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    ← Fintype.prod_subtype_mul_prod_subtype (fun e : c.SelectedEdge ↦ c.IsSelectedBy S e.val)]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold indexedObservable
    refine Fintype.prod_equiv (keptEdge c S hs) _ _ fun e ↦ ?_
    rw [extendLabel, dite_eq_left e.property]
    rfl
  · have he (e : c.NewlyTraced S) : extendLabel c S hs j e.val = 1 := dite_eq_right e.property
    simp only [he, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
    rfl

variable {r : ℕ}

theorem lift_trace (j : (c.restrict S hs).SelectedEdge → Direction D)
    (A : SiteRows G D r) (U : Finset V) :
    ((c.restrict S hs).selectedState A U * indexedObservable j).trace =
      (c.selectedState A U * rectKronecker (extendLabel c S hs j)).trace := by
  let s := c.splitSelected (D := D) S hs
  rw [c.selectedState_restrict, Matrix.trace_partialTraceRight_mul, lift_split,
    ← Matrix.trace_submatrix_equiv s.symm (c.selectedState A U * _),
    ← Matrix.submatrix_mul_equiv _ _ s.symm s.symm s.symm,
    Matrix.submatrix_submatrix]
  simp only [s, Equiv.self_comp_symm, Matrix.submatrix_id_id]

variable (x : V) (hx : x ∉ c.removed)

abbrev freshEdge (i : c.FreshEdge x) :=
  ((c.deletionSelectedFreshEquiv x hx).symm i).val

abbrev otherEdge (i : c.OtherSelectedEdge x) :=
  ((c.deletionSelectedOtherEquiv x hx).symm i).val

set_option maxHeartbeats 800000 in
theorem contact_split (f : (c.fullDeletion x).SelectedEdge → Matrix (Fin D) (Fin D) ℂ) :
    let e := c.splitDeletionSelected (D := D) x hx
    rectKronecker f = (rectKronecker (f ∘ freshEdge c x hx) ⊗ₖ
      rectKronecker (f ∘ otherEdge c x hx)).submatrix e e := by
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

theorem contact_trace (f : (c.fullDeletion x).SelectedEdge → Matrix (Fin D) (Fin D) ℂ)
    (A : SiteRows G D r) (U : Finset V) :
    ((c.fullDeletion x).selectedState A U * rectKronecker f).trace =
      (c.contactInput x hx A U * (rectKronecker (f ∘ freshEdge c x hx) ⊗ₖ
        rectKronecker (f ∘ otherEdge c x hx))).trace := by
  let s := c.splitDeletionSelected (D := D) x hx
  rw [contact_split c x hx, ← Matrix.trace_submatrix_equiv s.symm,
    ← Matrix.submatrix_mul_equiv _ _ s.symm s.symm s.symm, Matrix.submatrix_submatrix]
  simp only [s, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rfl

variable (J : Finset V) (keep : Bool)

theorem child_subset :
    (c.child x J keep).selected ⊆ (c.fullDeletion x).selected := by
  refine Finset.Subset.trans ?_ (c.child_selected_subset_fullDeletion x J)
  cases keep <;> simp [Cut.child, Cut.eraseRoot]

theorem selected_fresh (i : c.FreshEdge x) :
    (c.child x J keep).IsSelected (freshEdge c x hx i).val ↔
      i ∈ freshMask c x hx J := by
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
    cases keep <;> simp [Cut.child, Cut.eraseRoot, freshMask, he, ha, h₂, Ne.symm hb, hm]
  · have ha : a ≠ x := fun h ↦ hab (h.trans hb.symm)
    simp only [ha, ↓reduceIte] at hm
    rw [hb] at h₁
    cases keep <;> simp [Cut.child, Cut.eraseRoot, freshMask, he, hb, h₁, ha, Ne.symm ha, hm]

theorem selected_other (i : c.OtherSelectedEdge x) :
    (c.child x J keep).IsSelected (otherEdge c x hx i).val ↔ keep = true := by
  let a := i.val.val.val.val.1
  let b := i.val.val.val.val.2
  have ha : a ≠ x := fun h ↦ i.val.property (Or.inl h)
  have hb : b ≠ x := fun h ↦ i.val.property (Or.inr h)
  have he : (a,b) ∈ c.selected ∨ (b,a) ∈ c.selected := i.property
  change (a,b) ∈ (c.child x J keep).selected ∨ (b,a) ∈ (c.child x J keep).selected ↔ _
  cases keep <;> simp [Cut.child, Cut.eraseRoot, ha, hb, Ne.symm ha, Ne.symm hb, he]

def splitEdge : c.FreshEdge x ⊕ c.OtherSelectedEdge x ≃ (c.fullDeletion x).SelectedEdge :=
  (Equiv.sumCongr (c.deletionSelectedFreshEquiv x hx).symm
    (c.deletionSelectedOtherEquiv x hx).symm).trans
      (Equiv.sumCompl fun e : (c.fullDeletion x).SelectedEdge ↦ Cut.AtVertex x e.val.val)

def chosenEdge :
    (↥(freshMask c x hx J) ⊕ {_i : c.OtherSelectedEdge x // keep = true}) ≃
      (c.child x J keep).SelectedEdge := by
  let P (e : (c.fullDeletion x).SelectedEdge) := (c.child x J keep).IsSelected e.val
  let f := splitEdge c x hx
  let k := keptEdge (c.fullDeletion x) _ (child_subset c x J keep)
  let h : {i // P (f i)} ≃ {e // P e} := f.subtypeEquiv fun _ ↦ Iff.rfl
  let l := (Equiv.refl (c.FreshEdge x)).subtypeEquiv
    (p := fun i ↦ i ∈ freshMask c x hx J) (q := fun i ↦ P (f (.inl i)))
    fun i ↦ (selected_fresh c x hx J keep i).symm
  let r := (Equiv.refl (c.OtherSelectedEdge x)).subtypeEquiv
    (p := fun _ ↦ keep = true) (q := fun i ↦ P (f (.inr i)))
    fun i ↦ (selected_other c x hx J keep i).symm
  exact (Equiv.sumCongr l r).trans (Equiv.subtypeSum.symm.trans (h.trans k))

def oldLabels :
    ({_i : c.OtherSelectedEdge x // keep = true} → Direction D) ≃ OldLabel c x D keep := by
  cases keep
  · exact { toFun := fun _ ↦ PUnit.unit
            invFun := fun _ i ↦ Bool.false_ne_true i.property |>.elim
            left_inv := fun _ ↦ funext fun i ↦ (Bool.false_ne_true i.property).elim
            right_inv := fun _ ↦ rfl }
  · exact { toFun := fun j i ↦ j ⟨i, rfl⟩
            invFun := fun j i ↦ j i.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }

def chosenLabels : ((c.child x J keep).SelectedEdge → Direction D) ≃
    (freshMask c x hx J → Direction D) × OldLabel c x D keep :=
  ((chosenEdge c x hx J keep).symm.arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
      (oldLabels c x keep)))

abbrev childLift (j : (c.child x J keep).SelectedEdge → Direction D) :=
  extendLabel (c.fullDeletion x) _ (child_subset c x J keep) j

set_option maxHeartbeats 650000 in
theorem lift_fresh (j : (c.child x J keep).SelectedEdge → Direction D) :
    childLift c x J keep j ∘ freshEdge c x hx =
      masked (freshMask c x hx J) (observable ∘ (chosenLabels c x hx J keep j).1) := by
  funext i
  simp only [Function.comp_apply, childLift, extendLabel, masked]
  by_cases h : i ∈ freshMask c x hx J
  · rw [dite_eq_left h, dite_eq_left ((selected_fresh c x hx J keep i).mpr h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (mt (selected_fresh c x hx J keep i).mp h)]

set_option maxHeartbeats 650000 in
theorem lift_other (j : (c.child x J keep).SelectedEdge → Direction D) :
    rectKronecker (childLift c x J keep j ∘ otherEdge c x hx) =
      oldProbe c x D keep (chosenLabels c x hx J keep j).2 := by
  cases keep
  · have h (i : c.OtherSelectedEdge x) :
        childLift c x J false j (otherEdge c x hx i) = 1 :=
      dite_eq_right (mt (selected_other c x hx J false i).mp Bool.false_ne_true)
    ext a b
    simp only [rectKronecker_apply, Function.comp_apply, h, oldProbe, Matrix.one_apply,
      Fintype.prod_boole, ← funext_iff]
  · ext a b
    rw [rectKronecker_apply]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, childLift, extendLabel]
    rw [dite_eq_left ((selected_other c x hx J true i).mpr rfl)]
    rfl

set_option maxHeartbeats 800000 in
theorem child_pairing (j : (c.child x J keep).SelectedEdge → Direction D)
    (A : SiteRows G D r) (U : Finset V) :
    let labels := chosenLabels c x hx J keep j
    ((c.child x J keep).selectedState A U * (c.child x J keep).selectedProduct j).trace =
      (c.contactInput x hx A U * (rectKronecker (masked (freshMask c x hx J)
        (observable ∘ labels.1)) ⊗ₖ oldProbe c x D keep labels.2)).trace := by
  have h := lift_trace (c.fullDeletion x) _ (child_subset c x J keep) j A U
  rw [contact_trace c x hx] at h
  intro labels
  unfold labels
  rw [← lift_fresh, ← lift_other]
  exact h

set_option maxHeartbeats 1000000 in
/-- The selected energy, summed over the old labels, is precisely the
observed child error. Both alternatives for the old cut are included. -/
theorem child_observed (A : SiteRows G D r) (U B : Finset V)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B) :
    (∑ i, frameEnergy (mask (freshMask c x hx J) .selected) (childSignals c x hx A U B keep i)) =
      (c.child x J keep).observedErrorAt A B U := by
  let : DecidableEq ↥(freshMask c x hx J) := Subtype.instDecidableEq
  simp only [childSignals, selected_energy, child_signal_physical c x hx A U B _ hU hB,
    Cut.observedErrorAt]
  rw [sum_comm, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (chosenLabels c x hx J keep) _ _ fun j ↦ ?_
  rw [← Cut.trace_tensor_observable, sub_mul, Matrix.trace_sub, sub_mul, Matrix.trace_sub,
    child_pairing c x hx, child_pairing c x hx]

end PEPSProofs.LowCorner
