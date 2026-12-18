import PEPSProofs.FrontierExteriorTrace

/-! Relate the actual cut states to the exterior sectors at arbitrary bond dimension. -/

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive

open FrontierMatrixSectors

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The full exterior matrix register in a fixed order of the selected legs. -/
def exteriorRegisterIndex (n : ℕ) : Unit × Register D n ≃ Fin (D ^ n) :=
  Fintype.equivOfCardEq (by simp [register_card])

def exteriorRegisterMatrix (n : ℕ) (A : Matrix (Fin (D ^ n)) (Fin (D ^ n)) ℂ) :
    Matrix (Unit × Register D n) (Unit × Register D n) ℂ :=
  A.submatrix (exteriorRegisterIndex n) (exteriorRegisterIndex n)

private abbrev KeptBoundary {n : ℕ} (choose : Fin n → Bool) := {i : Fin n // choose i = true}
private abbrev TracedBoundary {n : ℕ} (choose : Fin n → Bool) := {i : Fin n // ¬ choose i = true}

private def boundaryMaskIndex {n : ℕ} (choose : Fin n → Bool) :
    (KeptBoundary choose → Fin D) × (TracedBoundary choose → Fin D) ≃ (Fin n → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun i => choose i = true) (fun _ => Fin D)).symm

/-- A numbered basis of the selected exterior, respecting the original
order of its half-edges. -/
def Cut.numberedExteriorIndex (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) :
    Fin (D ^ n) ≃ (c.SelectedEdge → Fin D) :=
  (exteriorRegisterIndex n).symm.trans <| (Equiv.uniqueProd (Register D n) Unit).trans <|
    (FrontierParseval.registerLabels n).trans ((c.selectedOrder order).arrowCongr (Equiv.refl (Fin D)))

/-- The actual selected boundary state with a fixed exterior numbering. -/
def Cut.numberedExteriorState {p n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (A : SiteRows G D p) (U : Finset V) : Matrix (Fin (D ^ n)) (Fin (D ^ n)) ℂ :=
  (c.selectedState A U).submatrix (c.numberedExteriorIndex order) (c.numberedExteriorIndex order)

private def Cut.maskKeptEquiv (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) :
    KeptBoundary choose ≃ (c.maskCut order choose).SelectedEdge :=
  ((c.selectedOrder order).subtypeEquiv (fun i => (c.maskCut_isSelected order choose i).symm)).trans
    (Equiv.subtypeSubtypeEquivSubtype (fun {_} h =>
      h.elim (fun h => Or.inl (c.maskSelection_subset order choose h))
        (fun h => Or.inr (c.maskSelection_subset order choose h))))

private def Cut.maskTracedEquiv (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool) :
    TracedBoundary choose ≃ c.NewlyTraced (c.maskSelection order choose) :=
  (c.selectedOrder order).subtypeEquiv (fun i => not_congr (c.maskCut_isSelected order choose i).symm)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem Cut.mask_split_labels (c : Cut G) {n : ℕ} (order : Fin n ≃ c.selected) (choose : Fin n → Bool)
    (b : KeptBoundary choose → Fin D) (t : TracedBoundary choose → Fin D) :
    let s := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (Fin D))
    let d := (c.maskTracedEquiv order choose).arrowCongr (Equiv.refl (Fin D))
    (c.splitSelected (c.maskSelection order choose) (c.maskSelection_subset order choose)).symm (s b, d t) =
      ((c.selectedOrder order).arrowCongr (Equiv.refl (Fin D))) (boundaryMaskIndex choose (b, t)) := by
  intro s d
  funext e
  obtain ⟨i, rfl⟩ := (c.selectedOrder order).surjective e
  have hOrder : ((c.selectedOrder order).arrowCongr (Equiv.refl (Fin D))
      (boundaryMaskIndex choose (b,t))) (c.selectedOrder order i) = boundaryMaskIndex choose (b,t) i := by
    change boundaryMaskIndex choose (b,t) ((c.selectedOrder order).symm (c.selectedOrder order i)) = _
    rw [Equiv.symm_apply_apply]
  rw [hOrder]
  let S := c.maskSelection order choose
  let hS := c.maskSelection_subset order choose
  let c' := c.maskCut order choose
  let nested := Equiv.piEquivPiSubtypeProd (fun e : c.SelectedEdge => c'.IsSelected e.val) (fun _ => Fin D)
  let eKept : {e : c.SelectedEdge // c'.IsSelected e.val} ≃ c'.SelectedEdge :=
    Equiv.subtypeSubtypeEquivSubtype (fun {_} h =>
      h.elim (fun h => Or.inl (hS h)) (fun h => Or.inr (hS h)))
  change (nested.trans (Equiv.prodCongr (eKept.arrowCongr (Equiv.refl (Fin D))) (Equiv.refl _))).symm
      (s b, d t) (c.selectedOrder order i) = _
  rw [Equiv.symm_trans_apply]
  by_cases hi : choose i = true
  · have hs : c'.IsSelected (c.selectedOrder order i).val := (c.maskCut_isSelected order choose i).mpr hi
    simp only [nested, Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dite_eq_left hs]
    have hLabel : boundaryMaskIndex choose (b,t) i = b ⟨i,hi⟩ := by
      simp only [boundaryMaskIndex, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hi]
    rw [hLabel]
    change b ((c.maskKeptEquiv order choose).symm (c.maskKeptEquiv order choose ⟨i,hi⟩)) = b ⟨i,hi⟩
    rw [Equiv.symm_apply_apply]
  · have hs : ¬ c'.IsSelected (c.selectedOrder order i).val := fun h => hi ((c.maskCut_isSelected order choose i).mp h)
    simp only [nested, Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dite_eq_right hs]
    have hLabel : boundaryMaskIndex choose (b,t) i = t ⟨i,hi⟩ := by
      simp only [boundaryMaskIndex, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hi]
    rw [hLabel]
    change t ((c.maskTracedEquiv order choose).symm (c.maskTracedEquiv order choose ⟨i,hi⟩)) = t ⟨i,hi⟩
    rw [Equiv.symm_apply_apply]

private theorem partialTrace_reindex_of_index_eq {L P S P' S' : Type*} [Fintype S] [Fintype S']
    (A : Matrix L L ℂ) (q : P × S → L) (s : P' → P) (d : S' ≃ S)
    (u : P' × S' → L) (h : ∀ i j, q (s i, d j) = u (i, j)) :
    (Matrix.partialTraceRight (A.submatrix q q)).submatrix s s = Matrix.partialTraceRight (A.submatrix u u) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply]
  rw [← d.sum_comp]
  exact Fintype.sum_congr _ _ fun k => by rw [h, h]

set_option maxHeartbeats 900000 in
/-- After any exterior mask, the actual cut state is exactly the marginal
of the numbered exterior state, including the separately traced edges. -/
theorem Cut.mask_selectedState_numberedExterior {p n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (choose : Fin n → Bool) (A : SiteRows G D p) (U : Finset V) :
    let s := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (Fin D))
    let e := fun t => ((), maskRegisterIndex (D := D) choose t)
    let X := exteriorRegisterMatrix n (c.numberedExteriorState order A U)
    ((c.maskCut order choose).selectedState A U).submatrix s s = Matrix.partialTraceRight (X.submatrix e e) := by
  intro s e X
  let d := (c.maskTracedEquiv order choose).arrowCongr (Equiv.refl (Fin D))
  let S := c.maskSelection order choose
  let q := c.splitSelected (D := D) S (c.maskSelection_subset order choose)
  let M := (c.selectedState A U).submatrix q.symm q.symm
  let u := (c.numberedExteriorIndex (D := D) order) ∘ (exteriorRegisterIndex n) ∘ e
  have hIndex (b : KeptBoundary choose → Fin D) (t : TracedBoundary choose → Fin D) :
      q.symm (s b, d t) = c.numberedExteriorIndex order (exteriorRegisterIndex n (e (b,t))) := by
    rw [show q.symm (s b, d t) = _ from c.mask_split_labels order choose b t]
    simp only [Cut.numberedExteriorIndex, Equiv.trans_apply, Equiv.symm_apply_apply, e, maskRegisterIndex,
      Equiv.uniqueProd_apply, Equiv.apply_symm_apply, boundaryMaskIndex, maskIndex]
  have hReindex : (Matrix.partialTraceRight M).submatrix s s =
      Matrix.partialTraceRight ((c.selectedState A U).submatrix u u) :=
    partialTrace_reindex_of_index_eq _ q.symm s d u hIndex
  calc
    _ = (Matrix.partialTraceRight M).submatrix s s := by
      exact congrArg (fun Z : Matrix ((c.maskCut order choose).SelectedEdge → Fin D)
        ((c.maskCut order choose).SelectedEdge → Fin D) ℂ => Z.submatrix s s)
        (c.selectedState_restrict S (c.maskSelection_subset order choose) A U)
    _ = _ := hReindex

private theorem exterior_partialTrace_sub {α β : Type*} [Fintype β] (A B : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceRight (A - B) = Matrix.partialTraceRight A - Matrix.partialTraceRight B :=
  (Matrix.partialTraceRightLM (α := α) (β := β)).map_sub A B

set_option maxHeartbeats 800000 in
/-- The observed error of the masked actual cut is the corresponding sector
of the original numbered exterior state difference. -/
theorem Cut.mask_observedErrorAt_eq_uniform_sector [NeZero D] {p n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (choose : Fin n → Bool) (A : SiteRows G D p) (U U' : Finset V) :
    (c.maskCut order choose).observedErrorAt A U U' =
      projectedMarginalSquared n Unit
        (exteriorRegisterMatrix n (c.numberedExteriorState order A U' - c.numberedExteriorState order A U)) choose := by
  classical
  let c' := c.maskCut order choose
  let jEquiv := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (FrontierTracelessBasis.Direction D))
  let s := (c.maskKeptEquiv order choose).arrowCongr (Equiv.refl (Fin D))
  let e := fun t => ((), maskRegisterIndex (D := D) choose t)
  let Z := c'.selectedState A U' - c'.selectedState A U
  let R := fun W => exteriorRegisterMatrix n (c.numberedExteriorState order A W)
  change c'.observedErrorAt A U U' = projectedMarginalSquared n Unit (R U' - R U) choose
  rw [sector_eq_marginal_product_coordinates_uniform]
  change c'.observedErrorAt A U U' = ∑ l : KeptBoundary choose → (FrontierTracelessBasis.Direction D),
    ‖(Matrix.partialTraceRight ((R U' - R U).submatrix e e) * indexedObservable l).trace‖ ^ 2
  have hM (W : Finset V) : Matrix.partialTraceRight ((R W).submatrix e e) = (c'.selectedState A W).submatrix s s :=
    (c.mask_selectedState_numberedExterior order choose A W).symm
  have hX : Matrix.partialTraceRight ((R U' - R U).submatrix e e) = Z.submatrix s s := by
    simp only [Matrix.submatrix_sub, Pi.sub_apply, exterior_partialTrace_sub, hM, Z]
  rw [hX, Cut.observedErrorAt, ← jEquiv.sum_comp]
  refine Fintype.sum_congr _ _ fun l => ?_
  change ‖(Z * indexedObservable (jEquiv l)).trace‖ ^ 2 =
    ‖(Z.submatrix s s * indexedObservable l).trace‖ ^ 2
  have hObs : (indexedObservable (jEquiv l)).submatrix s s = indexedObservable l := by
    ext r t
    simp only [Matrix.submatrix_apply, indexedObservable]
    exact Fintype.prod_equiv (c.maskKeptEquiv order choose).symm _ _ fun j => rfl
  rw [← hObs, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

end

end PEPSProofs.FrontierFive
