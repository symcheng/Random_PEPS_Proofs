import PEPSProofs.FrontierFiveParseval
import PEPSProofs.FrontierGraphCut
import PEPSProofs.FrontierTraceDecay
import PEPSProofs.GraphGaussian
import TNLean.PEPS.Examples.HoneycombCluster
import QICLean.Analysis.RectangularTraceNormAlgebra

/-! The actual cut-state coordinates in the four-leg trace-norm readout. -/

open Matrix MeasureTheory
open scoped BigOperators Kronecker Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive

open FrontierSectors FrontierFiveBasis FrontierFiveParseval
open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)

noncomputable section

/-- A tensor product of one-leg traceless observables over a set of named legs. -/
def indexedObservable {ι : Type*} [Fintype ι] {D : ℕ} (label : ι → FrontierTracelessBasis.Direction D) :
    Matrix (ι → Fin D) (ι → Fin D) ℂ :=
  fun r s => ∏ j, FrontierTracelessBasis.observable (label j) (r j) (s j)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

/-- A product observable on the selected exposed half-edges of a cut. -/
def Cut.selectedProduct {D : ℕ} (c : Cut G) (label : c.SelectedEdge → FrontierTracelessBasis.Direction D) :
    Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ := indexedObservable label

/-- Squared projected error at one actual Gaussian draw and cut. -/
def Cut.observedErrorAt {D : ℕ} (c : Cut G) (A : SiteRows G D p) (U U' : Finset V) : ℝ :=
  ∑ j : c.SelectedEdge → FrontierTracelessBasis.Direction D,
    ‖((c.selectedState A U' - c.selectedState A U) * c.selectedProduct j).trace‖ ^ 2

/-- The chosen order on neighbours fixes the incident-bond order at the hole. -/
def incidentOrder (v : V) (order : Fin 4 ≃ G.neighborFinset v) : Fin 4 ≃ IncidentEdge G v :=
  order.trans (incidentEdgeEquivNeighborFinset G v).symm

/-- The four-leg probe index, ordered consistently with the mask of selected neighbours. -/
def orderedCavityIndex (v : V) (order : Fin 4 ≃ G.neighborFinset v) : Fin 625 ≃ SiteIndex G 5 v :=
  fourLegIndex.symm.trans <| (Equiv.uniqueProd (Register 4) Unit).trans <|
    (registerLabels 4).trans ((incidentOrder v order).arrowCongr (Equiv.refl (Fin 5)))

/-- The cavity matrix in the fixed neighbour order used by the four-leg sectors. -/
def orderedCavity (v : V) (order : Fin 4 ≃ G.neighborFinset v) (A : SiteRows G 5 p) (U : Finset V) :
    Matrix (Fin 625) (Fin 625) ℂ :=
  (cavityState (activityOperators A U) v).submatrix (orderedCavityIndex v order) (orderedCavityIndex v order)

theorem orderedCavity_trace (v : V) (order : Fin 4 ≃ G.neighborFinset v) (A : SiteRows G 5 p) (U : Finset V) :
    (orderedCavity v order A U).trace = (cavityState (activityOperators A U) v).trace :=
  Matrix.trace_submatrix_equiv _ _

theorem measurable_orderedCavity (v : V) (order : Fin 4 ≃ G.neighborFinset v) (U : Finset V) :
    Measurable (fun x : gaussianGraphSamples G 5 p => orderedCavity v order (gaussianGraphRows x) U) := by
  let e := (orderedCavityIndex v order).trans (Fintype.equivFin (SiteIndex G 5 v))
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hEntry (x : gaussianGraphSamples G 5 p) : orderedCavity v order (gaussianGraphRows x) U i j =
      gaussianGraphCavityState (gaussianGraphRows x) U v (e i) (e j) := by
    simp only [orderedCavity, gaussianGraphCavityState, Matrix.submatrix_apply, e, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  simp_rw [hEntry]
  exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp (measurable_gaussianGraphCavityState U v))

/-- The change in numbering used by the sectors preserves the actual probe trace distance. -/
theorem orderedCavity_traceNorm_sub (v : V) (order : Fin 4 ≃ G.neighborFinset v)
    (A : SiteRows G 5 p) (U U' : Finset V) :
    Matrix.traceNorm (orderedCavity v order A U' - orderedCavity v order A U) =
      Matrix.traceNorm (gaussianGraphCavityState A U' v - gaussianGraphCavityState A U v) := by
  let M := cavityState (activityOperators A U') v - cavityState (activityOperators A U) v
  let e := orderedCavityIndex v order
  let f := Fintype.equivFin (SiteIndex G 5 v)
  change Matrix.traceNorm (Matrix.reindex e.symm e.symm M) = Matrix.traceNorm (Matrix.reindex f f M)
  rw [← Matrix.rectangularTraceNorm_square, ← Matrix.rectangularTraceNorm_square,
    Matrix.rectangularTraceNorm_reindex, Matrix.rectangularTraceNorm_reindex]

omit [LinearOrder V] in
theorem selectedNeighbors_mem_iff (v : V) (order : Fin 4 ≃ G.neighborFinset v)
    (choose : Fin 4 → Bool) (i : Fin 4) :
    ((order i).val ∈ selectedNeighbors v order choose) ↔ choose i = true := by
  simp only [selectedNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨j, h, hj⟩
    have he : j = i := order.injective (Subtype.ext hj)
    simpa [he] using h
  · exact fun h => ⟨i, h, rfl⟩

/-- The ordered half-edge indices agree with the mask used by `oneHoleSector`. -/
def holeOrder (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool) :
    Fin 4 ≃ (Cut.oneHoleSector (G := G) v (selectedNeighbors v order choose)).BoundaryEdge :=
  (incidentOrder v order).trans
    ((Cut.oneHoleSector (G := G) v (selectedNeighbors v order choose)).oneHoleBoundaryEquiv v rfl).symm

theorem holeOrder_isSelected (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool)
    (i : Fin 4) : (Cut.oneHoleSector (G := G) v (selectedNeighbors v order choose)).IsSelected (holeOrder v order choose i)
      ↔ choose i = true := by
  let J := selectedNeighbors v order choose
  let c := Cut.oneHoleSector (G := G) v J
  have hJ : J ⊆ (Cut.emptyCut G).freshNeighbors v := by
    rw [Cut.emptyCut_freshNeighbors]
    exact selectedNeighbors_subset v order choose
  have hSelected : c.selected = J.image (fun z => (z, v)) := by
    change ((Cut.emptyCut G).child v J false).selected = _
    rw [Cut.child_eq_eraseRoot _ v J hJ]
    simp [Cut.eraseRoot]
  have ha : G.Adj v (order i : V) := (G.mem_neighborFinset v _).mp (order i).2
  have hneq : (order i : V) ≠ v := (G.ne_of_adj ha).symm
  have hEdge : (holeOrder v order choose i).val = ManyBody.Edge.ofAdj ha := rfl
  change ((holeOrder v order choose i).val.val.1, (holeOrder v order choose i).val.val.2) ∈ c.selected ∨
    ((holeOrder v order choose i).val.val.2, (holeOrder v order choose i).val.val.1) ∈ c.selected ↔ _
  rw [hEdge, hSelected]
  rcases ManyBody.Edge.ofAdj_endpoints ha with h | h
  · simpa [J, h.1, h.2, Finset.mem_image, hneq, hneq.symm] using selectedNeighbors_mem_iff v order choose i
  · simpa [J, h.1, h.2, Finset.mem_image, hneq, hneq.symm] using selectedNeighbors_mem_iff v order choose i

private abbrev Kept {n : ℕ} (choose : Fin n → Bool) := {i : Fin n // choose i = true}
private abbrev Dropped {n : ℕ} (choose : Fin n → Bool) := {i : Fin n // ¬ choose i = true}

section MarginalCoordinates

variable {D : ℕ}

private def keptDirectionEquiv {n : ℕ} (choose : Fin n → Bool) (i : Kept choose) :
    (FrontierParseval.LegDirection D) (choose i) ≃ (FrontierTracelessBasis.Direction D) := Equiv.cast (congrArg (FrontierParseval.LegDirection D) i.property)

@[instance_reducible] private def droppedDirectionUnique {n : ℕ} (choose : Fin n → Bool) (i : Dropped choose) :
    Unique ((FrontierParseval.LegDirection D) (choose i)) := by
  have h : choose i = false := Bool.not_eq_true _ |>.mp i.property
  rw [h]
  exact inferInstanceAs (Unique Unit)

private def keptLabelsEquiv {n : ℕ} (choose : Fin n → Bool) :
    (∀ i, (FrontierParseval.LegDirection D) (choose i)) ≃ (Kept choose → (FrontierTracelessBasis.Direction D)) := by
  letI (i : Dropped choose) : Unique ((FrontierParseval.LegDirection D) (choose i)) := droppedDirectionUnique choose i
  exact (Equiv.piEquivPiSubtypeProd (fun i => choose i = true) (fun i => (FrontierParseval.LegDirection D) (choose i))).trans
    (((Equiv.piCongrRight (keptDirectionEquiv choose)).prodCongr (Equiv.refl _)).trans (Equiv.prodUnique _ _))

private theorem keptLabelsEquiv_apply {n : ℕ} (choose : Fin n → Bool) (l : ∀ i, (FrontierParseval.LegDirection D) (choose i))
    (i : Kept choose) : keptLabelsEquiv choose l i = keptDirectionEquiv choose i (l i) := rfl

private theorem maskObservable_kept {n : ℕ} (choose : Fin n → Bool) (i : Kept choose)
    (j : (FrontierParseval.LegDirection D) (choose i)) : FrontierParseval.legObservable (choose i) j = FrontierTracelessBasis.observable (keptDirectionEquiv choose i j) := by
  have hMask (b : Bool) (h : b = true) (d : (FrontierParseval.LegDirection D) b) :
      FrontierParseval.legObservable b d = FrontierTracelessBasis.observable (Equiv.cast (congrArg (FrontierParseval.LegDirection D) h) d) := by
    subst b
    rfl
  exact hMask _ i.property j

private theorem maskObservable_dropped {n : ℕ} (choose : Fin n → Bool) (i : Dropped choose)
    (j : (FrontierParseval.LegDirection D) (choose i)) : FrontierParseval.legObservable (choose i) j = 1 := by
  rcases i with ⟨i, hi⟩
  have h : choose i = false := Bool.not_eq_true _ |>.mp hi
  revert j
  rw [h]
  exact fun _ => rfl

def maskIndex {n : ℕ} (choose : Fin n → Bool) :
    (Kept choose → Fin D) × (Dropped choose → Fin D) ≃ (Fin n → Fin D) :=
  (Equiv.piEquivPiSubtypeProd (fun i => choose i = true) (fun _ => Fin D)).symm

private theorem maskIndex_kept {n : ℕ} (choose : Fin n → Bool)
    (x : (Kept choose → Fin D) × (Dropped choose → Fin D)) (i : Kept choose) :
    maskIndex choose x i = x.1 i := by
  simp only [maskIndex, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left i.property]

private theorem maskIndex_dropped {n : ℕ} (choose : Fin n → Bool)
    (x : (Kept choose → Fin D) × (Dropped choose → Fin D)) (i : Dropped choose) :
    maskIndex choose x i = x.2 i := by
  simp only [maskIndex, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right i.property]

def maskRegisterIndex {n : ℕ} (choose : Fin n → Bool) :
    (Kept choose → Fin D) × (Dropped choose → Fin D) ≃ FrontierMatrixSectors.Register D n :=
  (maskIndex choose).trans (FrontierParseval.registerLabels n).symm

private theorem maskObservable_reindex {n : ℕ} (choose : Fin n → Bool) (l : ∀ i, (FrontierParseval.LegDirection D) (choose i)) :
    (FrontierParseval.sectorObservable n choose l).submatrix (maskRegisterIndex choose) (maskRegisterIndex choose) =
      indexedObservable (keptLabelsEquiv choose l) ⊗ₖ (1 : Matrix (Dropped choose → Fin D) (Dropped choose → Fin D) ℂ) := by
  classical
  ext r s
  rw [Matrix.submatrix_apply, FrontierParseval.sectorObservable_entries]
  simp only [maskRegisterIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => choose i = true)]
  change ((∏ i : Kept choose, FrontierParseval.legObservable (choose i) (l i) (maskIndex choose r i) (maskIndex choose s i)) *
    (∏ i : Dropped choose, FrontierParseval.legObservable (choose i) (l i) (maskIndex choose r i) (maskIndex choose s i))) =
    indexedObservable (keptLabelsEquiv choose l) r.1 s.1 *
      (1 : Matrix (Dropped choose → Fin D) (Dropped choose → Fin D) ℂ) r.2 s.2
  apply congrArg₂ (· * ·)
  · unfold indexedObservable
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [maskIndex_kept choose r i, maskIndex_kept choose s i, keptLabelsEquiv_apply]
    exact congrFun (congrFun (maskObservable_kept choose i (l i)) (r.1 i)) (s.1 i)
  · have hDrop (i : Dropped choose) :
        FrontierParseval.legObservable (choose i) (l i) (maskIndex choose r i) (maskIndex choose s i) =
          if r.2 i = s.2 i then (1 : ℂ) else 0 := by
      rw [maskIndex_dropped choose r i, maskIndex_dropped choose s i]
      have h := congrFun (congrFun (maskObservable_dropped choose i (l i)) (r.2 i)) (s.2 i)
      simpa only [Matrix.one_apply] using h
    simp_rw [hDrop]
    rw [Matrix.one_apply]
    by_cases h : r.2 = s.2
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem readRight_unit_norm_sq {ι : Type*} [Fintype ι]
    (A : Matrix (Unit × ι) (Unit × ι) ℂ) (X : Matrix ι ι ℂ) :
    ‖readRight A X‖ ^ 2 = ‖((A.submatrix (fun i => ((), i)) (fun i => ((), i))) * X).trace‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum]
  simp only [Fintype.sum_unique, readRight_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]

/-- After undoing the single spectator `Unit`, the sector is the
sum of product-observable coordinates of its ordinary selected marginal. -/
theorem sector_eq_marginal_product_coordinates_uniform [NeZero D] {n : ℕ} (choose : Fin n → Bool)
    (A : Matrix (Unit × FrontierMatrixSectors.Register D n) (Unit × FrontierMatrixSectors.Register D n) ℂ) :
    let e := fun t => ((), maskRegisterIndex choose t)
    let X := Matrix.partialTraceRight (A.submatrix e e)
    FrontierMatrixSectors.projectedMarginalSquared n Unit A choose =
      ∑ l : Kept choose → (FrontierTracelessBasis.Direction D), ‖(X * indexedObservable l).trace‖ ^ 2 := by
  classical
  intro e X
  rw [FrontierParseval.projectedMarginalSquared_eq_coordinates, ← (keptLabelsEquiv choose).sum_comp]
  refine Fintype.sum_congr _ _ fun l => ?_
  rw [readRight_unit_norm_sq]
  let k := maskRegisterIndex (D := D) choose
  let B := A.submatrix (fun i => ((), i)) (fun i => ((), i))
  let O := FrontierParseval.sectorObservable n choose l
  have hsub : (B * O).submatrix k k = B.submatrix k k * O.submatrix k k :=
    (Matrix.submatrix_mul_equiv B O k k k).symm
  have htrace : (B * O).trace = (X * indexedObservable (keptLabelsEquiv choose l)).trace := calc
    _ = ((B * O).submatrix k k).trace := (Matrix.trace_submatrix_equiv k _).symm
    _ = (B.submatrix k k * (indexedObservable (keptLabelsEquiv choose l) ⊗ₖ 1)).trace := by
      rw [hsub, maskObservable_reindex]
    _ = _ := (Matrix.trace_partialTraceRight_mul _ _).symm
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) htrace

end MarginalCoordinates

theorem sector_eq_marginal_product_coordinates {n : ℕ} (choose : Fin n → Bool)
    (A : Matrix (Unit × Register n) (Unit × Register n) ℂ) :
    let e := fun t => ((), maskRegisterIndex (D := 5) choose t)
    let X := Matrix.partialTraceRight (A.submatrix e e)
    projectedMarginalSquared n Unit A choose =
      ∑ l : Kept choose → Direction, ‖(X * indexedObservable l).trace‖ ^ 2 :=
  sector_eq_marginal_product_coordinates_uniform (D := 5) choose A

private abbrev holeCut (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool) :=
  Cut.oneHoleSector (G := G) v (selectedNeighbors v order choose)

/-- Selected coordinate positions are the selected exposed half-edges. -/
def holeSelectedEquiv (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool) :
    Kept choose ≃ (holeCut v order choose).SelectedEdge :=
  (holeOrder v order choose).subtypeEquiv fun i => (holeOrder_isSelected v order choose i).symm

private def holeDroppedEquiv (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool) :
    Dropped choose ≃ (holeCut v order choose).TracedEdge :=
  (holeOrder v order choose).subtypeEquiv fun i => not_congr (holeOrder_isSelected v order choose i).symm

private theorem hole_split_labels (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool)
    (b : Kept choose → Fin 5) (t : Dropped choose → Fin 5) :
    let c := holeCut v order choose
    let s := (holeSelectedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
    let d := (holeDroppedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
    c.splitBoundary.symm (s b, d t) = maskIndex choose (b, t) ∘ (holeOrder v order choose).symm := by
  intro c s d
  funext e
  obtain ⟨i, rfl⟩ := (holeOrder v order choose).surjective e
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hi : choose i = true
  · have hs := (holeOrder_isSelected v order choose i).mpr hi
    change (Equiv.piEquivPiSubtypeProd c.IsSelected (fun _ => Fin 5)).symm (s b, d t) _ = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hs, maskIndex_kept choose (b,t) ⟨i,hi⟩]
    change b ((holeSelectedEquiv v order choose).symm (holeSelectedEquiv v order choose ⟨i, hi⟩)) = b ⟨i, hi⟩
    rw [Equiv.symm_apply_apply]
  · have hs := fun h => hi ((holeOrder_isSelected v order choose i).mp h)
    change (Equiv.piEquivPiSubtypeProd c.IsSelected (fun _ => Fin 5)).symm (s b, d t) _ = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hs, maskIndex_dropped choose (b,t) ⟨i,hi⟩]
    change t ((holeDroppedEquiv v order choose).symm (holeDroppedEquiv v order choose ⟨i, hi⟩)) = t ⟨i, hi⟩
    rw [Equiv.symm_apply_apply]

private theorem hole_ordered_index (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool)
    (b : Kept choose → Fin 5) (t : Dropped choose → Fin 5) :
    let c := holeCut v order choose
    let s := (holeSelectedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
    let d := (holeDroppedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
    (c.oneHoleIndexEquiv (D := 5) v rfl).symm (c.splitBoundary.symm (s b, d t)) =
      orderedCavityIndex v order (fourLegIndex ((), maskRegisterIndex choose (b, t))) := by
  intro c s d
  rw [hole_split_labels v order choose b t]
  unfold orderedCavityIndex
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  funext i
  change maskIndex choose (b,t) ((holeOrder v order choose).symm ((c.oneHoleBoundaryEquiv v rfl).symm i)) =
    registerLabels 4 (maskRegisterIndex choose (b,t)) ((incidentOrder v order).symm i)
  rw [show (holeOrder v order choose).symm ((c.oneHoleBoundaryEquiv v rfl).symm i) =
    (incidentOrder v order).symm i from by
      change (incidentOrder v order).symm ((c.oneHoleBoundaryEquiv v rfl) ((c.oneHoleBoundaryEquiv v rfl).symm i)) = _
      rw [Equiv.apply_symm_apply]]
  rw [maskRegisterIndex, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The selected state of a one-hole cut is the literal cavity marginal in
the mask order, with no trace rescaling. -/
theorem oneHole_selectedState_orderedCavity (v : V) (order : Fin 4 ≃ G.neighborFinset v)
    (choose : Fin 4 → Bool) (A : SiteRows G 5 p) (U : Finset V) :
    let c := holeCut v order choose
    let s := (holeSelectedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
    let e := fun t => ((), maskRegisterIndex choose t)
    let X := fourLegMatrix (orderedCavity v order A U)
    (c.selectedState A U).submatrix s s = Matrix.partialTraceRight (X.submatrix e e) := by
  intro c s e X
  let d := (holeDroppedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
  rw [c.selectedState_oneHole v rfl A U]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply, Function.comp_apply, X, fourLegMatrix,
    orderedCavity, e]
  rw [← d.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hole_ordered_index, hole_ordered_index]

theorem indexedObservable_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {D : ℕ}
    (e : ι ≃ κ) (l : ι → FrontierTracelessBasis.Direction D) :
    (indexedObservable ((e.arrowCongr (Equiv.refl (FrontierTracelessBasis.Direction D))) l)).submatrix
      (e.arrowCongr (Equiv.refl (Fin D))) (e.arrowCongr (Equiv.refl (Fin D))) = indexedObservable l := by
  ext r s
  simp only [Matrix.submatrix_apply, indexedObservable]
  exact Fintype.prod_equiv e.symm _ _ fun j => rfl

private theorem marginal_sub {α β : Type*} [Fintype β] (A B : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceRight (A - B) = Matrix.partialTraceRight A - Matrix.partialTraceRight B :=
  (Matrix.partialTraceRightLM (α := α) (β := β)).map_sub A B

set_option maxHeartbeats 700000 in
/-- The four-leg mask tests exactly the retained legs of the actual one-hole
cut, with the correct ordinary trace on its omitted legs. -/
theorem oneHole_observedErrorAt_eq_sector (v : V) (order : Fin 4 ≃ G.neighborFinset v)
    (choose : Fin 4 → Bool) (A : SiteRows G 5 p) (U U' : Finset V) :
    (holeCut v order choose).observedErrorAt A U U' =
      projectedMarginalSquared 4 Unit (fourLegMatrix (orderedCavity v order A U' - orderedCavity v order A U))
        choose := by
  classical
  let c := holeCut v order choose
  let jEquiv := (holeSelectedEquiv v order choose).arrowCongr (Equiv.refl Direction)
  let s := (holeSelectedEquiv v order choose).arrowCongr (Equiv.refl (Fin 5))
  let e := fun t => ((), maskRegisterIndex (D := 5) choose t)
  let Z := c.selectedState A U' - c.selectedState A U
  let R := fun W => fourLegMatrix (orderedCavity v order A W)
  change c.observedErrorAt A U U' = projectedMarginalSquared 4 Unit (R U' - R U) choose
  rw [sector_eq_marginal_product_coordinates]
  have hM (W : Finset V) : Matrix.partialTraceRight ((R W).submatrix e e) = (c.selectedState A W).submatrix s s :=
    (oneHole_selectedState_orderedCavity v order choose A W).symm
  have hX : Matrix.partialTraceRight ((R U' - R U).submatrix e e) = Z.submatrix s s := by
    simp only [Matrix.submatrix_sub, Pi.sub_apply, marginal_sub, hM, Z]
  rw [hX, Cut.observedErrorAt, ← jEquiv.sum_comp]
  refine Fintype.sum_congr _ _ fun l => ?_
  change ‖(Z * indexedObservable (jEquiv l)).trace‖ ^ 2 =
    ‖(Z.submatrix s s * indexedObservable l).trace‖ ^ 2
  have hObs : (indexedObservable (jEquiv l)).submatrix s s = indexedObservable l :=
    indexedObservable_submatrix (holeSelectedEquiv v order choose) l
  rw [← hObs, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

/-- The actual cut error moments satisfy the compatibility premise of the
four-leg trace-decay theorem by the pointwise cavity-sector identity. -/
theorem oneHole_moment_compatibility {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : V) (order : Fin 4 ≃ G.neighborFinset v) (choose : Fin 4 → Bool)
    (samples : Ω → SiteRows G 5 p) (U U' : Finset V) :
    (∫ x, projectedMarginalSquared 4 Unit
      (fourLegMatrix (orderedCavity v order (samples x) U' - orderedCavity v order (samples x) U)) choose ∂μ) =
      ∫ x, (holeCut v order choose).observedErrorAt (samples x) U U' ∂μ := by
  exact integral_congr_ae (ae_of_all μ fun x => (oneHole_observedErrorAt_eq_sector v order choose (samples x) U U').symm)

end

end PEPSProofs.FrontierFive
