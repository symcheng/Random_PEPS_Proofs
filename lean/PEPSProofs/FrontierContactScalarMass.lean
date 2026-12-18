import PEPSProofs.FrontierContactMatrix

/-! Fresh-only marginals of the actual contact deletion. -/

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive.Cut

open Classical FrontierMatrixSectors

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

local instance (c : Cut G) (x : V) : DecidableEq (c.FreshEdge x) := Classical.decEq _

/-- The scalar comparison keeps every fresh bond until the sector
expansion, while tracing all old spectators. -/
abbrev scalarFullDeletion (c : Cut G) (x : V) := c.child x (c.freshNeighbors x) false

private theorem scalarFull_subset (c : Cut G) (x : V) :
    (c.scalarFullDeletion x).selected ⊆ (c.fullDeletion x).selected := by
  intro e he
  simp only [scalarFullDeletion, child, eraseRoot, Bool.false_eq_true, ite_false, Finset.empty_union] at he
  exact Finset.mem_union_right _ he

private theorem scalarFull_selected_iff (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (q : (c.fullDeletion x).SelectedEdge) : (c.scalarFullDeletion x).IsSelected q.val ↔ AtVertex x q.val.val := by
  constructor
  · intro h
    have hm (e : V × V) (he : e ∈ (c.scalarFullDeletion x).selected) : e.2 = x := by
      simp only [scalarFullDeletion, child, eraseRoot, Bool.false_eq_true, ite_false, Finset.empty_union] at he
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      exact (congrArg Prod.snd hj).symm
    exact h.elim (fun h => Or.inr (hm _ h)) (fun h => Or.inl (hm _ h))
  · intro hInc
    let t := (c.fullDeletion x).selectedEdgeEquiv.symm q
    have hAdj := ((c.fullDeletion x).valid t.val t.property).1
    have hEdge : ManyBody.Edge.ofAdj hAdj = q.val.val :=
      congrArg (fun a : (c.fullDeletion x).SelectedEdge => a.val.val)
        ((c.fullDeletion x).selectedEdgeEquiv.apply_symm_apply q)
    have hFirst : t.val.1 ≠ x := fun h => ((c.fullDeletion x).valid _ t.property).2.1
      (h.symm ▸ Finset.mem_insert_self _ _)
    have hSecond : t.val.2 = x := by
      rcases ManyBody.Edge.ofAdj_endpoints hAdj with hl | hr
      · rw [hEdge] at hl
        exact hl.2.symm.trans (hInc.resolve_left (fun h => hFirst (hl.1.symm.trans h)))
      · rw [hEdge] at hr
        exact hr.1.symm.trans (hInc.resolve_right (fun h => hFirst (hr.2.symm.trans h)))
    have hNoOld : t.val ∉ c.selected := fun ht => hx (hSecond ▸ (c.valid _ ht).2.2)
    have hPairs : t.val ∈ (c.freshNeighbors x ∩ c.freshNeighbors x).image (fun v => (v,x)) := by
      have ht := t.property
      simp only [fullDeletion, child, eraseRoot, ite_true, Finset.mem_union] at ht
      exact ht.resolve_left (fun h => hNoOld (Finset.mem_filter.mp h).1)
    have ht : t.val ∈ (c.scalarFullDeletion x).selected := by
      simpa [scalarFullDeletion, child, eraseRoot, Finset.inter_self] using hPairs
    rcases ManyBody.Edge.ofAdj_endpoints hAdj with hl | hr
    · rw [hEdge] at hl
      exact Or.inl (by rw [hl.1, hl.2]; exact ht)
    · rw [hEdge] at hr
      exact Or.inr (by rw [hr.1, hr.2]; exact ht)

/-- The fresh-only scalar child's selected half-edges are exactly the
fresh input indices of the parent contact channel. -/
def scalarFullSelectedEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (c.scalarFullDeletion x).SelectedEdge ≃ c.FreshEdge x :=
  ((Equiv.subtypeSubtypeEquivSubtype (fun {_} h =>
    h.elim (fun h => Or.inl (c.scalarFull_subset x h)) (fun h => Or.inr (c.scalarFull_subset x h)))).symm.trans
    (Equiv.subtypeEquivRight (c.scalarFull_selected_iff x hx))).trans (c.deletionSelectedFreshEquiv x hx)

private def scalarFullTracedEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (c.fullDeletion x).NewlyTraced (c.scalarFullDeletion x).selected ≃ c.OtherSelectedEdge x :=
  (Equiv.subtypeEquivRight (fun j => not_congr (c.scalarFull_selected_iff x hx j))).trans
    (c.deletionSelectedOtherEquiv x hx)

private theorem scalarFull_selected_split (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    let full := c.fullDeletion x
    let Q := (c.scalarFullDeletion x).selected
    let a := (c.scalarFullSelectedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
    let b := (c.scalarFullTracedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
    (full.splitSelected Q (c.scalarFull_subset x) (D := D)).trans (a.prodCongr b) = c.splitDeletionSelected x hx := by
  intro full Q a b
  apply Equiv.ext
  intro z
  apply Prod.ext
  · funext i
    rfl
  · funext i
    rfl

set_option maxHeartbeats 900000 in
/-- Tracing the old spectator labels of a joint deletion input gives the
actual full fresh-only scalar child, with no second normalization. -/
theorem partialTraceRight_contactInput_eq_scalarFull (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    let a := (c.scalarFullSelectedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
    Matrix.partialTraceRight (c.contactInput x hx A U) =
      ((c.scalarFullDeletion x).selectedState A U).submatrix a.symm a.symm := by
  intro a
  let full := c.fullDeletion x
  let Q := (c.scalarFullDeletion x).selected
  let b := (c.scalarFullTracedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
  let d : (full.SelectedEdge → Fin D) ≃
      ((c.scalarFullDeletion x).SelectedEdge → Fin D) × (full.NewlyTraced Q → Fin D) :=
    full.splitSelected Q (c.scalarFull_subset x)
  have hD : d.trans (a.prodCongr b) = c.splitDeletionSelected (D := D) x hx :=
    c.scalarFull_selected_split x hx
  have hRestrict : (c.scalarFullDeletion x).selectedState A U =
      Matrix.partialTraceRight ((full.selectedState A U).submatrix d.symm d.symm) :=
    full.selectedState_restrict Q (c.scalarFull_subset x) A U
  rw [contactInput, ← hD]
  change Matrix.partialTraceRight ((full.selectedState A U).submatrix
    (d.symm ∘ (a.prodCongr b).symm) (d.symm ∘ (a.prodCongr b).symm)) = _
  rw [← Matrix.submatrix_submatrix, Matrix.partialTraceRight_submatrix_prod_equiv a b, ← hRestrict]

private theorem scalarChild_selected (c : Cut G) (x : V) (J : Finset V) (e : V × V) :
    e ∈ (c.child x J false).selected ↔ e.1 ∈ J ∧ e.1 ∈ c.freshNeighbors x ∧ e.2 = x := by
  rcases e with ⟨v,w⟩
  simp [child, eraseRoot, and_assoc, eq_comm]

private def scalarFreshPairEquiv (c : Cut G) (x : V) : c.freshNeighbors x ≃ (c.scalarFullDeletion x).selected where
  toFun v := ⟨(v.val,x), (c.scalarChild_selected x (c.freshNeighbors x) _).mpr ⟨v.property,v.property,rfl⟩⟩
  invFun e := ⟨e.val.1, ((c.scalarChild_selected x (c.freshNeighbors x) _).mp e.property).2.1⟩
  left_inv _ := rfl
  right_inv e := Subtype.ext (Prod.ext rfl ((c.scalarChild_selected x (c.freshNeighbors x) _).mp e.property).2.2.symm)

private theorem scalarChild_subset_full (c : Cut G) (x : V) (J : Finset V) :
    (c.child x J false).selected ⊆ (c.scalarFullDeletion x).selected := by
  intro e he
  obtain ⟨_, hf, hx⟩ := (c.scalarChild_selected x J e).mp he
  exact (c.scalarChild_selected x (c.freshNeighbors x) e).mpr ⟨hf,hf,hx⟩

/-- For a numbered fresh register, the actual scalar child is its ordinary
mask, selecting exactly the requested fresh neighbours. -/
theorem scalarChild_eq_maskCut (c : Cut G) (x : V) {n : ℕ} (fresh : Fin n ≃ c.freshNeighbors x) (J : Finset V) :
    c.child x J false = (c.scalarFullDeletion x).maskCut (fresh.trans (c.scalarFreshPairEquiv x))
      (fun i => decide ((fresh i).val ∈ J)) := by
  let full := c.scalarFullDeletion x
  let order := fresh.trans (c.scalarFreshPairEquiv x)
  let mask := fun i => decide ((fresh i).val ∈ J)
  change full.restrict (c.child x J false).selected (c.scalarChild_subset_full x J) = full.maskCut order mask
  congr 1
  ext e
  have hsubset := full.maskSelection_subset order mask
  by_cases he : e ∈ full.selected
  · obtain ⟨i, hi⟩ := order.surjective ⟨e,he⟩
    have hit : (order i).val = e := congrArg Subtype.val hi
    rw [← hit, full.maskSelection_mem_iff order mask i, c.scalarChild_selected x J]
    simp [order, scalarFreshPairEquiv, mask, (fresh i).property]
  · have hn : e ∉ (c.child x J false).selected := fun h => he (c.scalarChild_subset_full x J h)
    have hm : e ∉ full.maskSelection order mask := fun h => he (hsubset h)
    simp only [hn, hm]

private theorem scalarMask_omittedCount (c : Cut G) (x : V) {n : ℕ} (fresh : Fin n ≃ c.freshNeighbors x)
    (J : Finset V) :
    omittedCount (fun i => decide ((fresh i).val ∈ J)) = (c.freshNeighbors x \ J).card := by
  unfold omittedCount
  apply Finset.card_bij (fun i _ => (fresh i).val)
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨(fresh i).property, by
      simpa using (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact fresh.injective (Subtype.ext h)
  · intro w hw
    obtain ⟨hwF, hwJ⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨i, hi⟩ := fresh.surjective ⟨w,hwF⟩
    exact ⟨i, by simp [hi, hwJ], congrArg Subtype.val hi⟩

private theorem scalarChild_weighted_energy [NeZero D] (c : Cut G) (x : V) {n : ℕ} (fresh : Fin n ≃ c.freshNeighbors x)
    (J : Finset V) (A : SiteRows G D p) (U U' : Finset V) :
    let full := c.scalarFullDeletion x
    let order := fresh.trans (c.scalarFreshPairEquiv x)
    let mask := fun i => decide ((fresh i).val ∈ J)
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).observedErrorAt A U U' =
      (1 / (D : ℝ)) ^ omittedCount mask * projectedMarginalSquared n Unit
        (exteriorRegisterMatrix n (full.numberedExteriorState order A U' - full.numberedExteriorState order A U)) mask := by
  intro full order mask
  have h := full.mask_observedErrorAt_eq_uniform_sector order mask A U U'
  have hEq : c.child x J false = full.maskCut order mask := c.scalarChild_eq_maskCut x fresh J
  have hCount : omittedCount mask = (c.freshNeighbors x \ J).card := c.scalarMask_omittedCount x fresh J
  rw [hEq, h, hCount]

/-- The squared Hilbert–Schmidt norm of the actual fresh marginal used in
the conditional scalar estimate. -/
def contactScalarMass (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p) (U U' : Finset V) : ℝ :=
  ‖Matrix.partialTraceRight (c.contactInput x hx A U' - c.contactInput x hx A U)‖ ^ 2

/-- The entrywise scalar moment mass is the same Hilbert–Schmidt energy. -/
theorem contactScalarMass_eq_pairSum (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) :
    let M := Matrix.partialTraceRight (c.contactInput x hx A U' - c.contactInput x hx A U)
    c.contactScalarMass x hx A U U' = ∑ ij : (c.FreshEdge x → Fin D) × (c.FreshEdge x → Fin D),
      Complex.normSq (M ij.1 ij.2) := by
  intro M
  change ‖M‖ ^ 2 = _
  simp only [Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]

private theorem contactPartialTrace_sub {I S : Type*} [Fintype S]
    (A B : Matrix (I × S) (I × S) ℂ) :
    Matrix.partialTraceRight (A - B) = Matrix.partialTraceRight A - Matrix.partialTraceRight B :=
  (Matrix.partialTraceRightLM (α := I) (β := S)).map_sub A B

set_option maxHeartbeats 1200000 in
/-- The scalar conditional moment's fresh marginal has exactly the
weighted energies of the actual fresh-only children. -/
theorem contactScalarMass_eq_scalar_children [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) :
    c.contactScalarMass x hx A U U' = ∑ J ∈ (c.freshNeighbors x).powerset,
      (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).observedErrorAt A U U' := by
  let full := c.scalarFullDeletion x
  let n := Fintype.card (c.freshNeighbors x : Finset V)
  let fresh : Fin n ≃ c.freshNeighbors x := (Fintype.equivFin _).symm
  let order := fresh.trans (c.scalarFreshPairEquiv x)
  let Z := full.numberedExteriorState order A U' - full.numberedExteriorState order A U
  let M := full.selectedState A U' - full.selectedState A U
  let a := (c.scalarFullSelectedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
  let E := contactChoiceEquiv fresh
  let err := fun b : Fin n → Bool => (1 / (D : ℝ)) ^ omittedCount b * projectedMarginalSquared n Unit (exteriorRegisterMatrix n Z) b
  let weight := fun J : (c.freshNeighbors x).powerset => (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J.val).card *
    (c.child x J.val false).observedErrorAt A U U'
  have hM : Matrix.partialTraceRight (c.contactInput x hx A U' - c.contactInput x hx A U) = M.submatrix a.symm a.symm := by
    let Z0 := fun W => (full.selectedState A W).submatrix a.symm a.symm
    have hState (W : Finset V) : Matrix.partialTraceRight (c.contactInput x hx A W) = Z0 W :=
      c.partialTraceRight_contactInput_eq_scalarFull x hx A W
    calc
      _ = Matrix.partialTraceRight (c.contactInput x hx A U') - Matrix.partialTraceRight (c.contactInput x hx A U) :=
        contactPartialTrace_sub (c.contactInput x hx A U') (c.contactInput x hx A U)
      _ = Z0 U' - Z0 U := congrArg₂ (· - ·) (hState U') (hState U)
      _ = _ := by
        ext i j
        simp only [Z0, M, Matrix.sub_apply, Matrix.submatrix_apply]
  have hNorm : c.contactScalarMass x hx A U U' = ‖Z‖ ^ 2 := by
    let u := full.numberedExteriorIndex (D := D) order
    have hZ : Z = M.submatrix u u := by
      ext i j
      simp only [Z, M, u, numberedExteriorState, Matrix.sub_apply, Matrix.submatrix_apply]
    calc
      _ = ‖M.submatrix a.symm a.symm‖ ^ 2 := congrArg (fun K => ‖K‖ ^ 2) hM
      _ = ‖M‖ ^ 2 := congrArg (· ^ 2) (Matrix.frobenius_norm_submatrix_equiv M a.symm a.symm)
      _ = ‖M.submatrix u u‖ ^ 2 := congrArg (· ^ 2) (Matrix.frobenius_norm_submatrix_equiv M u u).symm
      _ = ‖Z‖ ^ 2 := congrArg (fun K => ‖K‖ ^ 2) hZ.symm
  have hWeight (b : Fin n → Bool) : weight (E b) = err b := by
    have hMask : (fun i => decide ((fresh i).val ∈ (E b).val)) = b := E.symm_apply_apply b
    have h : weight (E b) = err (fun i => decide ((fresh i).val ∈ (E b).val)) :=
      c.scalarChild_weighted_energy x fresh (E b).val A U U'
    exact h.trans (congrArg err hMask)
  have hAgg : (∑ b, err b) = ∑ J, weight J := by
    rw [← E.sum_comp weight]
    exact Finset.sum_congr rfl fun b _ => (hWeight b).symm
  have hSum : (∑ b, err b) = ‖Z‖ ^ 2 := by
    simpa only [err, sectorSquared_eq_projMarginal, exteriorRegisterMatrix, Matrix.frobenius_norm_submatrix_equiv] using
      sum_sectorSquared_eq n (exteriorRegisterMatrix n Z)
  calc
    _ = ‖Z‖ ^ 2 := hNorm
    _ = ∑ b, err b := hSum.symm
    _ = ∑ J, weight J := hAgg
    _ = _ := Finset.sum_coe_sort (c.freshNeighbors x).powerset
      (fun J => (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).observedErrorAt A U U')

open MeasureTheory in
/-- The actual Gaussian fresh marginal is integrable, and the empty
sector has zero mean since both child states have trace one almost surely. -/
theorem integral_contactScalarMass_eq_scalarChoices [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (U U' : Finset V) :
    let μ := gaussianGraphLaw G D p
    let f := fun z => c.contactScalarMass x hx (gaussianGraphRows z) U U'
    Integrable f μ ∧ (∫ z, f z ∂μ) =
      ∑ J ∈ c.scalarChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        (c.child x J false).gaussianErrorMean (D := D) (p := p) U U' := by
  intro μ f
  let fJ := fun (J : Finset V) (z : gaussianGraphSamples G D p) =>
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).observedErrorAt (gaussianGraphRows z) U U'
  have hInt (J : Finset V) : Integrable (fJ J) μ :=
    ((c.child x J false).integrable_gaussianErrorAt (D := D) hp U U').const_mul _
  have hE (z : gaussianGraphSamples G D p) : f z = ∑ J ∈ (c.freshNeighbors x).powerset, fJ J z :=
    c.contactScalarMass_eq_scalar_children x hx (gaussianGraphRows z) U U'
  refine ⟨(integrable_finsetSum _ fun J _ => hInt J).congr (ae_of_all μ fun z => (hE z).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all μ hE), integral_finsetSum _ (fun J _ => hInt J)]
  have hEmpty : (c.child x ∅ false).selected = ∅ := by simp [child, eraseRoot]
  have hZero := (c.child x ∅ false).gaussianErrorMean_empty (D := D) hp U U' hEmpty
  have hSum := Finset.sum_erase_add (c.freshNeighbors x).powerset
    (fun J => (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).gaussianErrorMean (D := D) (p := p) U U')
    (Finset.mem_powerset.mpr (Finset.empty_subset _))
  simp only [fJ, integral_const_mul]
  change ∑ J ∈ (c.freshNeighbors x).powerset,
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).gaussianErrorMean (D := D) (p := p) U U' = _
  simpa only [hZero, mul_zero, add_zero, scalarChoices] using hSum.symm

open MeasureTheory in
theorem integral_contactScalarMass_eq_childErrors (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (U U' : Finset V) :
    let μ := gaussianGraphLaw G 5 p
    let f := fun z => c.contactScalarMass x hx (gaussianGraphRows z) U U'
    Integrable f μ ∧ (∫ z, f z ∂μ) =
      c.childErrors x (c.scalarChoices x) false (fun d => d.observedErrorMean (p := p) U U') := by
  simpa only [childErrors, choiceCoefficient, observedErrorMean, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Nat.cast_ofNat] using
      (c.integral_contactScalarMass_eq_scalarChoices (D := 5) x hx hp U U')


end

end PEPSProofs.FrontierFive.Cut
