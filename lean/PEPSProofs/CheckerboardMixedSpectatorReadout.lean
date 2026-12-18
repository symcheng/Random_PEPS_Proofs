import PEPSProofs.CheckerboardMixedSpectatorProbe
import PEPSProofs.FrontierInitialObservable

/-! The actual indexed spectator observables and joint physical compression. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable indexedObservable_submatrix)
open FrontierFive.Cut (AtVertex haarListOfFn)
open FrontierParseval (readRight readRight_apply)
open FrontierTracelessBasis (Direction observable directionsEquiv numberedObservable)
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar boundaryRotatedObservable bathLift)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem spectatorCut_selected_iff (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (e : c.BoundaryEdge) :
    (checkerboardSpectatorCut c x).IsSelected e ↔ c.IsSelected e ∧ ¬ AtVertex x e.val := by
  change ((e.val.val.1, e.val.val.2) ∈ c.selected.filter (fun q ↦ q.1 ≠ x) ∨
    (e.val.val.2, e.val.val.1) ∈ c.selected.filter (fun q ↦ q.1 ≠ x)) ↔ _
  simp only [Finset.mem_filter]
  constructor
  · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
    · exact ⟨Or.inl h, fun hi ↦ hi.elim hne (fun he ↦ hx (he ▸ (c.valid _ h).2.2))⟩
    · exact ⟨Or.inr h, fun hi ↦ hi.elim (fun he ↦ hx (he ▸ (c.valid _ h).2.2)) hne⟩
  · rintro ⟨h | h, hne⟩
    · exact Or.inl ⟨h, fun hEq ↦ hne (Or.inl hEq)⟩
    · exact Or.inr ⟨h, fun hEq ↦ hne (Or.inr hEq)⟩

/-- The old selected legs in the actual signed readout are the selected
legs of the spectator cut, with the same native edge labels. -/
def checkerboardOtherSelectedIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    (checkerboardSpectatorCut c x).SelectedEdge ≃ c.OtherSelectedEdge x where
  toFun e :=
    let h := (spectatorCut_selected_iff c x hx e.val).1 e.property
    ⟨⟨e.val, h.2⟩, h.1⟩
  invFun e := ⟨e.val.val, (spectatorCut_selected_iff c x hx e.val.val).2 ⟨e.property, e.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Factor the actual signed-readout probe over precisely its surviving
selected endpoints, in native virtual coordinates. -/
theorem checkerboardIndexedObservable_factor_spectator (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (j : c.OtherSelectedEdge x → Direction D) (a b : c.OtherSelectedEdge x → Fin D) :
    let r := checkerboardSpectatorCut c x
    let e := checkerboardOtherSelectedIndex c x hx
    indexedObservable j a b = ∏ v : r.AugmentedSite r.selectedEndpoints,
      ∏ i : r.ExposedSelected v.val,
        observable (j (e (r.selectedFiberEquiv.symm ⟨v, i⟩)))
          (a (e (r.selectedFiberEquiv.symm ⟨v, i⟩))) (b (e (r.selectedFiberEquiv.symm ⟨v, i⟩))) := by
  intro r e
  let q : r.SelectedEdge → Direction D := j ∘ e
  have he : indexedObservable j a b = r.selectedProduct q (a ∘ e) (b ∘ e) := by
    change (∏ i, observable (j i) (a i) (b i)) = ∏ i, observable (j (e i)) (a (e i)) (b (e i))
    exact (e.prod_comp (fun i ↦ observable (j i) (a i) (b i))).symm
  rw [he, r.selectedProduct_eq_fiber_product]
  rfl

private def spectatorParentSelectedIndex (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (v : (checkerboardSpectatorCut c x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) :
    (checkerboardSpectatorCut c x).ExposedSelected v.val ≃ c.ExposedSelected v.val where
  toFun e := ⟨e.val, ((spectatorCut_selected_iff c x hx e.val.val).1 e.property).1⟩
  invFun e := by
    refine ⟨e.val, (spectatorCut_selected_iff c x hx e.val.val).2 ⟨e.property, ?_⟩⟩
    have hMem : v.val.val ∈ c.selectedEndpoints.erase x :=
      Eq.mp (congrArg (fun S : Finset V ↦ v.val.val ∈ S) (checkerboardSpectatorCut_endpoints c x)) v.property
    have hne : v.val.val ≠ x := (Finset.mem_erase.mp hMem).1
    intro h
    have he : c.exposedEndpoint e.val.val = (⟨x, hx⟩ : c.Remaining) :=
      c.exposedEndpoint_eq_of_incident ⟨x, hx⟩ e.val.val h
    exact hne (congrArg Subtype.val (e.val.property.symm.trans he))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup the actual old selected labels directly into the native selected
slots of the original endpoint row numbering. -/
def checkerboardNativeOtherSelectedIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    let r := checkerboardSpectatorCut c x
    c.OtherSelectedEdge x ≃ (v : r.AugmentedSite r.selectedEndpoints) × c.ExposedSelected v.val :=
  (checkerboardOtherSelectedIndex c x hx).symm.trans
    ((checkerboardSpectatorCut c x).selectedFiberEquiv.trans
      (Equiv.sigmaCongrRight (spectatorParentSelectedIndex c x hx)))

local instance (c : Cut G) (x : V)
    (v : (checkerboardSpectatorCut c x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) :
    Fintype (c.ExposedSelected v.val) :=
  Fintype.ofInjective (fun e ↦ (e.val.val : c.BoundaryEdge))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- The signed readout probe has one original selected factor per surviving
spectator and preserves every native selected leg's value. -/
theorem checkerboardIndexedObservable_native_factors (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (j : c.OtherSelectedEdge x → Direction D)
    (a b : c.OtherSelectedEdge x → Fin D) :
    let r := checkerboardSpectatorCut c x
    let e := checkerboardNativeOtherSelectedIndex c x hx
    indexedObservable j a b = ∏ v : r.AugmentedSite r.selectedEndpoints,
      indexedObservable (fun i ↦ j (e.symm ⟨v, i⟩))
        (fun i ↦ a (e.symm ⟨v, i⟩)) (fun i ↦ b (e.symm ⟨v, i⟩)) := by
  intro r e
  change (∏ i, observable (j i) (a i) (b i)) = _
  rw [← e.symm.prod_comp, Fintype.prod_sigma]
  rfl

private abbrev KeptRow {X : Type*} (sharp : X → Prop) [DecidablePred sharp]
    (J : X → Type*) (p : ℕ) (v : X) := if sharp v then J v else Fin p × J v

def keptRow {X : Type*} (sharp : X → Prop) [DecidablePred sharp]
    (J : X → Type*) {p : ℕ} (v : X) (a : Fin p × J v) : KeptRow sharp J p v :=
  if h : sharp v then cast (ite_eq_left h).symm a.2 else cast (ite_eq_right h).symm a

private def wholeRow {X : Type*} (sharp : X → Prop) [DecidablePred sharp]
    (J : X → Type*) {p : ℕ} (v : X)
    (a : {v // sharp v} → Fin p) (b : KeptRow sharp J p v) : Fin p × J v :=
  if h : sharp v then (a ⟨v, h⟩, cast (ite_eq_left h) b) else cast (ite_eq_right h) b

private def jointSharpChart {X : Type*} (sharp : X → Prop) [DecidablePred sharp]
    (J : X → Type*) (p : ℕ) :
    ((v : X) → Fin p × J v) ≃ ({v // sharp v} → Fin p) × ((v : X) → KeptRow sharp J p v) where
  toFun f := (fun v ↦ (f v.val).1, fun v ↦ keptRow sharp J v (f v))
  invFun f v := wholeRow sharp J v f.1 (f.2 v)
  left_inv f := by
    funext v
    by_cases h : sharp v <;> simp [keptRow, wholeRow, h]
  right_inv f := by
    apply Prod.ext
    · funext v
      simp [wholeRow, v.property]
    · funext v
      by_cases h : sharp v <;> simp [keptRow, wholeRow, h]

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private abbrev ParentSpectator (c : Cut G) (x : V) (v : ChildSpectator c x) :=
  c.beforeDeletion (c.fullDeletion x) x rfl v.val

abbrev CheckerboardSharpSlots (c : Cut G) (x : V) (H : Finset V) (p : ℕ) :=
  {v : ChildSpectator c x // v.val.val ∈ H} → Fin p

abbrev CheckerboardMixedOldSlot (c : Cut G) (x : V) (H : Finset V)
    (D p : ℕ) (v : ChildSpectator c x) :=
  KeptRow (fun v : ChildSpectator c x ↦ v.val.val ∈ H)
    (fun v ↦ c.ExposedAt (ParentSpectator c x v) → Fin D) p v

abbrev CheckerboardUnrotatedSlots (c : Cut G) (x : V) (D : ℕ) :=
  checkerboardSpectatorMovedLabels c x D ×
    (c.fullDeletion x).ExteriorLabels (checkerboardSpectatorCut c x).selectedEndpoints D

/-- The actual child chart separates the joint sharp physical register
from the retained mixed spectator rows and the untouched fresh and exterior labels. -/
def checkerboardJointSharpBornIndex (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (D p : ℕ) :
    (c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p ≃
      CheckerboardSharpSlots c x H p ×
        (((v : ChildSpectator c x) → CheckerboardMixedOldSlot c x H D p v) ×
          CheckerboardUnrotatedSlots c x D) :=
  (checkerboardBornMovedChart c x hx D p).trans
    (((jointSharpChart (fun v : ChildSpectator c x ↦ v.val.val ∈ H)
        (fun v ↦ c.ExposedAt (ParentSpectator c x v) → Fin D) p).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

private abbrev JointRetainedLabels (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  ((v : ChildSpectator c x) → CheckerboardMixedOldSlot c x H D p v) × CheckerboardUnrotatedSlots c x D

local instance (c : Cut G) (x : V) (H : Finset V) : Fintype (CheckerboardSharpSlots c x H p) := by
  classical
  exact Pi.instFintype

local instance (c : Cut G) (x : V) (H : Finset V) (v : ChildSpectator c x) :
    Fintype (CheckerboardMixedOldSlot c x H D p v) := by
  classical
  unfold CheckerboardMixedOldSlot KeptRow
  split <;> infer_instance

local instance (c : Cut G) (x : V) :
    Fintype (checkerboardSpectatorMovedLabels c x D) := by
  classical
  exact Pi.instFintype

local instance (c : Cut G) (x : V) (H : Finset V) : Fintype (JointRetainedLabels c x H D p) := by
  classical
  exact instFintypeProd _ _

/-- Trace out all repeated sharp physical labels at once in the actual
augmented, normalized Born state. -/
def checkerboardJointSharpBornState (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) :
    Matrix (JointRetainedLabels c x H D p) (JointRetainedLabels c x H D p) ℂ :=
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let e := checkerboardJointSharpBornIndex c x hx H D p
  partialTraceLeft ((d.groupedDensity (bornDefectRows A H h) U S).submatrix e.symm e.symm)

/-- The joint physical compression preserves positivity and the trace
of the actual finite Born cavity. -/
theorem checkerboardJointSharpBornState_properties (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let B := checkerboardJointSharpBornState c x hx A H U h
    B.PosSemidef ∧ B.trace = (d.augmentedState (bornDefectRows A H h) U S).trace := by
  intro d S B
  let e := checkerboardJointSharpBornIndex c x hx H D p
  let f := (d.augmentedRegisterEquiv (D := D) (p := p) S).symm
  have hB : B = partialTraceLeft
      ((((d.augmentedState (bornDefectRows A H h) U S).submatrix f f)).submatrix e.symm e.symm) := rfl
  rw [hB]
  exact ⟨(((d.augmentedState_posSemidef (bornDefectRows A H h) U S).submatrix f).submatrix e.symm).partialTraceLeft,
    (trace_partialTraceLeft _).trans ((trace_submatrix_equiv e.symm _).trans (trace_submatrix_equiv f _))⟩

/-- A probe acting by identity on all sharp physical slots has exactly
its compressed trace pairing on the actual Born state. -/
theorem checkerboardJointSharpBornState_trace_pairing (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p)
    (F : Matrix (JointRetainedLabels c x H D p) (JointRetainedLabels c x H D p) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardJointSharpBornIndex c x hx H D p
    let B := (d.groupedDensity (bornDefectRows A H h) U S).submatrix e.symm e.symm
    let C := checkerboardJointSharpBornState c x hx A H U h
    (B * ((1 : Matrix (CheckerboardSharpSlots c x H p) (CheckerboardSharpSlots c x H p) ℂ) ⊗ₖ F)).trace =
      (C * F).trace := by
  intro d S e B C
  exact (trace_partialTraceLeft_mul F B).symm

private theorem readRight_trace_pairing {I R : Type*} [Fintype I] [Fintype R]
    (A : Matrix (I × R) (I × R) ℂ) (Q : Matrix R R ℂ) (F : Matrix I I ℂ) :
    (readRight A Q * F).trace = (A * (F ⊗ₖ Q)).trace := by
  classical
  have hRead : readRight A Q = partialTraceRight (A * ((1 : Matrix I I ℂ) ⊗ₖ Q)) := by
    ext i j
    rw [readRight_apply, partialTraceRight_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp [mul_ite]
  rw [hRead, trace_partialTraceRight_mul, mul_assoc, ← mul_kronecker_mul, one_mul, mul_one]

private abbrev FreshLabels (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev OldSelectedLabels (c : Cut G) (x : V) (D : ℕ) := c.OtherSelectedEdge x → Fin D
private abbrev OldTracedLabels (c : Cut G) (x : V) (D : ℕ) := c.OtherTracedEdge x → Fin D

/-- The child register keeps its actual input, old selected, old traced
and spectator physical labels together with their native identifications. -/
def checkerboardChildReadoutIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) (S : Finset V) :
    (FreshLabels c x D × OldSelectedLabels c x D) ×
      (OldTracedLabels c x D × (c.fullDeletion x).AugmentedRows S p) ≃
      (((c.fullDeletion x).BoundaryEdge → Fin D) × (c.fullDeletion x).AugmentedRows S p) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((c.childMarginalIndex x).trans (c.splitChildBoundary (c.fullDeletion x) x hx rfl).symm).prodCongr
      (Equiv.refl _))

local instance (c : Cut G) (x : V) : Fintype (FreshLabels c x D) := Fintype.ofFinite _

/-- The coefficient from the actual signed readout is the trace pairing
of the augmented state with the same probe, lifted by identity on
the old traced labels and the physical slots. -/
theorem checkerboardChildMarginal_readRight_trace_pairing (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U S : Finset V) (hS : S ⊆ U)
    (j : c.OtherSelectedEdge x → Direction D) (F : Matrix (FreshLabels c x D) (FreshLabels c x D) ℂ) :
    let d := c.fullDeletion x
    let e := checkerboardChildReadoutIndex (D := D) (p := p) c x hx S
    let O := (F ⊗ₖ indexedObservable j) ⊗ₖ (1 : Matrix
      (OldTracedLabels c x D × d.AugmentedRows S p) (OldTracedLabels c x D × d.AugmentedRows S p) ℂ)
    (readRight (checkerboardChildMarginal c x hx (d.cutState A U)) (indexedObservable j) * F).trace =
      (d.augmentedState A U S * O.submatrix e.symm e.symm).trace := by
  classical
  intro d e O
  let B := d.augmentedState A U S
  let B' := B.submatrix e e
  have hRead : partialTraceRight B' = checkerboardChildMarginal c x hx (d.cutState A U) := by
    rw [← d.partialTrace_augmentedState A U S hS]
    ext a b
    simp only [B', B, partialTraceRight_apply, Matrix.submatrix_apply,
      checkerboardChildMarginal, Fintype.sum_prod_type]
    rfl
  rw [readRight_trace_pairing, ← hRead, trace_partialTraceRight_mul]
  change (B' * O).trace = _
  rw [← trace_submatrix_equiv e (B * O.submatrix e.symm e.symm),
    ← submatrix_mul_equiv _ _ e e e, Matrix.submatrix_submatrix]
  have he : e.symm ∘ e = id := funext fun a ↦ e.symm_apply_apply a
  rw [he, Matrix.submatrix_id_id]

private theorem bathLift_reindex {A B : Type*} [DecidableEq A] {a b : ℕ}
    (e : A ≃ Fin a) (f : B ≃ Fin b) (P : Matrix (Fin b) (Fin b) ℂ) :
    (bathLift a P).submatrix (finProdFinEquiv ∘ e.prodCongr f) (finProdFinEquiv ∘ e.prodCongr f) =
      (1 : Matrix A A ℂ) ⊗ₖ P.submatrix f f := by
  ext x y
  simp [bathLift, Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem numberedSelectedProbe (c : Cut G) (v : c.Remaining)
    (label : c.ExposedSelected v → Direction D) :
    (numberedObservable (label ∘ c.selectedLabelOrder v)).submatrix
      (c.selectedLabelNumberingAt D v) (c.selectedLabelNumberingAt D v) = indexedObservable label := by
  let e := c.selectedLabelOrder v
  let f : (Fin (c.profile v.val).1 → Fin D) ≃ Fin (D ^ (c.profile v.val).1) :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))
  let m := (e.symm.arrowCongr (Equiv.refl (Fin D)))
  have hNum : c.selectedLabelNumberingAt D v = m.trans f := rfl
  have hBasis : numberedObservable (label ∘ e) = (indexedObservable (label ∘ e)).submatrix f.symm f.symm := rfl
  rw [hBasis, Matrix.submatrix_submatrix, hNum]
  have hMap : f.symm ∘ (m.trans f) = m := funext fun i ↦ f.symm_apply_apply (m i)
  rw [hMap]
  exact indexedObservable_submatrix e.symm label

/-- At a measured endpoint the exact numbered probe keeps the original
traced virtual labels as its identity bath. -/
theorem checkerboardSharpNumberedProbe_native [NeZero D] (c : Cut G) (hD : 1 < D)
    (v : c.AugmentedSite c.selectedEndpoints) (label : c.ExposedSelected v.val → Direction D)
    (a b : c.ExposedAt v.val → Fin D) :
    let E := checkerboardSharpHaarEndpointAt c hD v
    let e := checkerboardSharpEndpointNumbering c hD v
    let j := (directionsEquiv D _).symm (label ∘ c.selectedLabelOrder v.val)
    bathLift E.bath (E.observable j) (e a) (e b) =
      (if (fun i : c.ExposedTraced v.val ↦ a i.val) = (fun i : c.ExposedTraced v.val ↦ b i.val)
        then 1 else 0) *
      indexedObservable label (fun i ↦ a i.val) (fun i ↦ b i.val) := by
  classical
  intro E e j
  let A := c.ExposedTraced v.val → Fin D
  let B := c.ExposedSelected v.val → Fin D
  let eSplit : (c.ExposedAt v.val → Fin D) ≃ A × B :=
    (Equiv.piEquivPiSubtypeProd (fun i : c.ExposedAt v.val ↦ c.IsSelected i.val) (fun _ ↦ Fin D)).trans
      (Equiv.prodComm _ _)
  let eBath : A ≃ Fin (D ^ (c.profile v.val.val).2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, c.card_exposedTraced])
  let eSel := c.selectedLabelNumberingAt D v.val
  have he (z : c.ExposedAt v.val → Fin D) : e z = finProdFinEquiv ((eBath.prodCongr eSel) (eSplit z)) := rfl
  have hObs : E.observable j = numberedObservable (label ∘ c.selectedLabelOrder v.val) := by
    change numberedObservable (directionsEquiv D _ ((directionsEquiv D _).symm _)) = _
    rw [Equiv.apply_symm_apply]
  have h := congrFun (congrFun (bathLift_reindex eBath eSel (E.observable j)) (eSplit a)) (eSplit b)
  change bathLift E.bath (E.observable j) _ _ = _
  rw [he a, he b]
  change (bathLift (D ^ (c.profile v.val.val).2) (E.observable j)).submatrix
    (finProdFinEquiv ∘ eBath.prodCongr eSel) (finProdFinEquiv ∘ eBath.prodCongr eSel) (eSplit a) (eSplit b) = _
  refine h.trans ?_
  have hSelected : (E.observable j).submatrix eSel eSel = indexedObservable label :=
    (congrArg (fun P : Matrix (Fin (D ^ (c.profile v.val.val).1)) (Fin (D ^ (c.profile v.val.val).1)) ℂ ↦
      P.submatrix eSel eSel) hObs).trans (numberedSelectedProbe c v.val label)
  refine (congrArg (fun P : Matrix B B ℂ ↦
    ((1 : Matrix A A ℂ) ⊗ₖ P) (eSplit a) (eSplit b)) hSelected).trans ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rfl

/-- At an ordinary endpoint the numbered probe adds the physical row
to the original traced virtual identity bath. -/
theorem checkerboardOrdinaryNumberedProbe_native [NeZero D] (c : Cut G) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) (label : c.ExposedSelected v.val → Direction D)
    (a b : c.EndpointRows v.val D p) :
    let E := c.cutHaarEndpointAt D p hp v
    let e := c.endpointNumberingAt D p hp v
    let j := (directionsEquiv D _).symm (label ∘ c.selectedLabelOrder v.val)
    bathLift E.bath (E.observable j) (e a) (e b) =
      (if (a.1, (fun i : c.ExposedTraced v.val ↦ a.2 i.val)) =
          (b.1, (fun i : c.ExposedTraced v.val ↦ b.2 i.val)) then 1 else 0) *
      indexedObservable label (fun i ↦ a.2 i.val) (fun i ↦ b.2 i.val) := by
  classical
  intro E e j
  let A := Fin p × (c.ExposedTraced v.val → Fin D)
  let B := c.ExposedSelected v.val → Fin D
  let eSplit : c.EndpointRows v.val D p ≃ A × B :=
    ((Equiv.refl (Fin p)).prodCongr
      (Equiv.piEquivPiSubtypeProd (fun i : c.ExposedAt v.val ↦ c.IsSelected i.val) (fun _ ↦ Fin D))).trans
      (((Equiv.refl (Fin p)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let eBath : A ≃ Fin (p * D ^ (c.profile v.val.val).2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, c.card_exposedTraced])
  let eSel := c.selectedLabelNumberingAt D v.val
  have he (z : c.EndpointRows v.val D p) : e z = finProdFinEquiv ((eBath.prodCongr eSel) (eSplit z)) := rfl
  have hObs : E.observable j = numberedObservable (label ∘ c.selectedLabelOrder v.val) := by
    change numberedObservable (directionsEquiv D _ ((directionsEquiv D _).symm _)) = _
    rw [Equiv.apply_symm_apply]
  have hSelected : (E.observable j).submatrix eSel eSel = indexedObservable label :=
    (congrArg (fun P : Matrix (Fin (D ^ (c.profile v.val.val).1)) (Fin (D ^ (c.profile v.val.val).1)) ℂ ↦
      P.submatrix eSel eSel) hObs).trans (numberedSelectedProbe c v.val label)
  have h := congrFun (congrFun (bathLift_reindex eBath eSel (E.observable j)) (eSplit a)) (eSplit b)
  rw [he a, he b]
  refine h.trans ((congrArg (fun P : Matrix B B ℂ ↦
    ((1 : Matrix A A ℂ) ⊗ₖ P) (eSplit a) (eSplit b)) hSelected).trans ?_)
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rfl

def checkerboardNumberedMixedProbeAt [NeZero D] (c : Cut G) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : c.AugmentedSite c.selectedEndpoints)
    (label : c.ExposedSelected v.val → Direction D) (a b : c.EndpointRows v.val D p) : ℂ :=
  let j := (directionsEquiv D _).symm (label ∘ c.selectedLabelOrder v.val)
  if v.val.val ∈ H then
    let E := checkerboardSharpHaarEndpointAt c hD v
    let e := checkerboardSharpEndpointNumbering c hD v
    bathLift E.bath (E.observable j) (e a.2) (e b.2)
  else
    let E := c.cutHaarEndpointAt D p hp v
    let e := c.endpointNumberingAt D p hp v
    bathLift E.bath (E.observable j) (e a) (e b)

def checkerboardMixedBathIdentityAt (c : Cut G) (H : Finset V) (v : c.AugmentedSite c.selectedEndpoints)
    (a b : c.EndpointRows v.val D p) : ℂ := by
  classical
  exact if (fun i : c.ExposedTraced v.val ↦ a.2 i.val) = (fun i : c.ExposedTraced v.val ↦ b.2 i.val) ∧
      (v.val.val ∈ H ∨ a.1 = b.1) then 1 else 0

set_option maxHeartbeats 800000 in
theorem checkerboardNumberedMixedProbeAt_apply [NeZero D] (c : Cut G) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : c.AugmentedSite c.selectedEndpoints)
    (label : c.ExposedSelected v.val → Direction D) (a b : c.EndpointRows v.val D p) :
    checkerboardNumberedMixedProbeAt c H hD hp v label a b =
      checkerboardMixedBathIdentityAt c H v a b *
        indexedObservable label (fun i ↦ a.2 i.val) (fun i ↦ b.2 i.val) := by
  classical
  by_cases hv : v.val.val ∈ H
  · simp only [checkerboardNumberedMixedProbeAt, checkerboardMixedBathIdentityAt, hv, true_or, and_true]
    exact checkerboardSharpNumberedProbe_native c hD v label a.2 b.2
  · simp only [checkerboardNumberedMixedProbeAt, checkerboardMixedBathIdentityAt, hv, false_or]
    have h := checkerboardOrdinaryNumberedProbe_native c hp v label a b
    dsimp only at h
    refine h.trans ?_
    simp only [Prod.mk.injEq, and_comm]

private abbrev ChildExterior (c : Cut G) (x : V) :=
  (c.fullDeletion x).UnaugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private def freshChildBoundaryIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.FreshEdge x ≃ {e : (c.fullDeletion x).BoundaryEdge // AtVertex x e.val} where
  toFun e :=
    let u := (c.deletionSelectedFreshEquiv x hx).symm e
    ⟨u.val.val, u.property⟩
  invFun e := by
    refine ⟨⟨e.val.val, ?_⟩, e.property⟩
    have hBoundary : (e.val.val.val.1 ∈ insert x c.removed ∧ e.val.val.val.2 ∉ insert x c.removed) ∨
        (e.val.val.val.1 ∉ insert x c.removed ∧ e.val.val.val.2 ∈ insert x c.removed) := e.val.property
    have weaken (v : V) : v ∉ insert x c.removed → v ∉ c.removed :=
      fun hv h ↦ hv (Finset.mem_insert_of_mem h)
    rcases e.property with h | h
    · have hx₁ : e.val.val.val.1 ∈ insert x c.removed := h.symm ▸ Finset.mem_insert_self x c.removed
      exact ⟨h.symm ▸ hx, weaken _ ((hBoundary.resolve_right fun q ↦ q.1 hx₁).2)⟩
    · have hx₂ : e.val.val.val.2 ∈ insert x c.removed := h.symm ▸ Finset.mem_insert_self x c.removed
      exact ⟨weaken _ ((hBoundary.resolve_left fun q ↦ q.2 hx₂).1), h.symm ▸ hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev ChildFreshAt (c : Cut G) (x : V) (v : (c.fullDeletion x).Remaining) :=
  {e : (c.fullDeletion x).ExposedAt v // AtVertex x e.val.val}

private abbrev ChildOldAt (c : Cut G) (x : V) (v : (c.fullDeletion x).Remaining) :=
  {e : (c.fullDeletion x).ExposedAt v // ¬ AtVertex x e.val.val}

private def freshBySite (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.FreshEdge x ≃ (v : (c.fullDeletion x).Remaining) × ChildFreshAt c x v :=
  (freshChildBoundaryIndex c x hx).trans {
    toFun e := ⟨(c.fullDeletion x).exposedEndpoint e.val, ⟨⟨e.val, rfl⟩, e.property⟩⟩
    invFun a := ⟨a.2.val.val, a.2.property⟩
    left_inv _ := rfl
    right_inv a := by
      obtain ⟨v, ⟨⟨e, hv⟩, h⟩⟩ := a
      subst v
      rfl }

private def childFreshAtMoved (c : Cut G) (x : V) (hx : x ∉ c.removed) (v : (c.fullDeletion x).Remaining) :
    ChildFreshAt c x v ≃ c.MovedAt (c.fullDeletion x) x rfl v where
  toFun e :=
    let hV := (congrArg (fun w : (c.fullDeletion x).Remaining ↦ AtVertex w.val e.val.val.val)
      e.val.property).mp ((c.fullDeletion x).exposedEndpoint_incident e.val.val)
    let hI := ((freshChildBoundaryIndex c x hx).symm ⟨e.val.val, e.property⟩).val.property
    ⟨⟨⟨e.val.val.val, hV⟩, hI⟩, e.property⟩
  invFun e :=
    let a := freshChildBoundaryIndex c x hx ⟨⟨e.val.val.val, e.val.property⟩, e.property⟩
    ⟨⟨a.val, (c.fullDeletion x).exposedEndpoint_eq_of_incident v a.val e.val.val.property⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def piSplitProd {J : Type*} (A B : J → Type*) :
    ((v : J) → A v × B v) ≃ ((v : J) → A v) × ((v : J) → B v) :=
  ⟨fun z ↦ (fun v ↦ (z v).1, fun v ↦ (z v).2), fun z v ↦ (z.1 v, z.2 v),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every fresh input is in the projection-invariant register of the old
spectators, or in the exterior of those spectators. The other exterior
slots belong only to old unselected endpoints. -/
def checkerboardMovedExteriorFreshIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    (checkerboardSpectatorMovedLabels c x D × d.ExteriorLabels S D) ≃
      (c.FreshEdge x → Fin D) × ((v : ChildExterior c x) → ChildOldAt c x v.val → Fin D) := by
  classical
  intro d S
  let M := checkerboardSpectatorMovedLabels c x D
  let K := (v : ChildSpectator c x) → ChildFreshAt c x v.val → Fin D
  let N := (v : ChildExterior c x) → ChildFreshAt c x v.val → Fin D
  let R := (v : ChildExterior c x) → ChildOldAt c x v.val → Fin D
  let eM : M ≃ K := Equiv.piCongrRight fun v ↦
    (childFreshAtMoved c x hx v.val).symm.arrowCongr (Equiv.refl (Fin D))
  let eR : d.ExteriorLabels S D ≃ N × R :=
    (Equiv.piCongrRight fun v : ChildExterior c x ↦
      Equiv.piEquivPiSubtypeProd (fun i : d.ExposedAt v.val ↦ AtVertex x i.val.val) (fun _ ↦ Fin D)).trans
        (piSplitProd _ _)
  let eF : (c.FreshEdge x → Fin D) ≃ K × N :=
    ((freshBySite c x hx).arrowCongr (Equiv.refl (Fin D))).trans <|
      (Equiv.piCurry (fun _ _ ↦ Fin D)).trans <|
        Equiv.piEquivPiSubtypeProd (fun v : d.Remaining ↦ v.val ∈ S)
          (fun v ↦ ChildFreshAt c x v → Fin D)
  exact ((eM.prodCongr eR).trans (Equiv.prodAssoc K N R).symm).trans (eF.symm.prodCongr (Equiv.refl _))

def numberedRowTuple : {n : ℕ} → (es : Fin n → Endpoint D) →
    ((i : Fin n) → Fin (es i).Dim) ≃ BoundaryIndex (haarListOfFn es)
  | 0, _ => ⟨fun _ ↦ (), fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0, fun u ↦ by cases u; rfl⟩
  | n + 1, es => (Fin.consEquiv (fun i ↦ Fin (es i).Dim)).symm.trans
      ((Equiv.refl _).prodCongr (numberedRowTuple (fun i : Fin n ↦ es i.succ)))

def numberedDirectionTuple : {n : ℕ} → (es : Fin n → Endpoint D) →
    ((i : Fin n) → Fin ((D ^ 2 - 1) ^ (es i).selected)) ≃ BoundaryDirection (haarListOfFn es)
  | 0, _ => ⟨fun _ ↦ (), fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0, fun u ↦ by cases u; rfl⟩
  | n + 1, es => (Fin.consEquiv (fun i ↦ Fin ((D ^ 2 - 1) ^ (es i).selected))).symm.trans
      ((Equiv.refl _).prodCongr (numberedDirectionTuple (fun i : Fin n ↦ es i.succ)))

/-- The nested numbered probe used by the mixed Haar law has exactly the
product of the adjoint-rotated endpoint entries in the finite order. -/
theorem checkerboardNumberedAdjointProbe_entry {n : ℕ} (es : Fin n → Endpoint D)
    (W : (i : Fin n) → unitaryGroup (Fin (es i).Dim) ℂ)
    (j : (i : Fin n) → Fin ((D ^ 2 - 1) ^ (es i).selected))
    (a b : (i : Fin n) → Fin (es i).Dim) :
    let list := haarListOfFn es
    let Q := checkerboardBoundarySampleInv list (checkerboardBoundarySampleOfFn es W)
    boundaryRotatedObservable list Q (numberedDirectionTuple es j)
      (numberedRowTuple es a) (numberedRowTuple es b) =
        ∏ i, (es i).rotated (j i) ((W i)⁻¹) (a i) (b i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    change (1 : Matrix Unit Unit ℂ) () () = 1
    simp
  | succ n ih =>
    let tail (i : Fin n) := es i.succ
    let Wt (i : Fin n) := W i.succ
    let jt (i : Fin n) := j i.succ
    let atail (i : Fin n) := a i.succ
    let btail (i : Fin n) := b i.succ
    let list := haarListOfFn tail
    let Q := checkerboardBoundarySampleInv list (checkerboardBoundarySampleOfFn tail Wt)
    change (((es 0).rotated (j 0) ((W 0)⁻¹)) ⊗ₖ
      boundaryRotatedObservable list Q (numberedDirectionTuple tail jt))
        (a 0, numberedRowTuple tail atail) (b 0, numberedRowTuple tail btail) = _
    rw [Matrix.kroneckerMap_apply, ih tail Wt jt atail btail, Fin.prod_univ_succ]

def numberedMixedOldSlot [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) (v : ChildSpectator c x) :
    CheckerboardMixedOldSlot c x H D p v ≃ Fin (checkerboardMixedHaarEndpointAt c x H hD hp v).Dim := by
  let w : c.AugmentedSite c.selectedEndpoints := by
    have hMem : v.val.val ∈ c.selectedEndpoints.erase x :=
      Eq.mp (congrArg (fun S : Finset V ↦ v.val.val ∈ S) (checkerboardSpectatorCut_endpoints c x)) v.property
    exact ⟨ParentSpectator c x v, Finset.mem_of_mem_erase hMem⟩
  change (if v.val.val ∈ H then (c.ExposedAt (ParentSpectator c x v) → Fin D)
    else Fin p × (c.ExposedAt (ParentSpectator c x v) → Fin D)) ≃
      Fin ((if v.val.val ∈ H then checkerboardSharpHaarEndpointAt c hD w
        else c.cutHaarEndpointAt D p hp w)).Dim
  by_cases hv : v.val.val ∈ H
  · rw [ite_eq_left hv, ite_eq_left hv]
    exact checkerboardSharpEndpointNumbering c hD w
  · rw [ite_eq_right hv, ite_eq_right hv]
    exact c.endpointNumberingAt D p hp w

/-- The retained mixed rows use exactly the original product Haar list,
with the measured endpoint numbered only on its virtual register. -/
def checkerboardMixedRetainedIndex [NeZero D] (c : Cut G) (x : V) (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) :
    ((v : ChildSpectator c x) → CheckerboardMixedOldSlot c x H D p v) ≃
      BoundaryIndex (checkerboardMixedHaarList c x H hD hp) :=
  let order : Fin (Fintype.card (ChildSpectator c x)) ≃ ChildSpectator c x :=
    (Fintype.equivFin _).symm
  (Equiv.piCongrLeft' (fun v ↦ CheckerboardMixedOldSlot c x H D p v) order.symm).trans
    ((Equiv.piCongrRight (fun i ↦ numberedMixedOldSlot c x H hD hp (order i))).trans
      (numberedRowTuple (fun i ↦ checkerboardMixedHaarEndpointAt c x H hD hp (order i))))

private abbrev MixedRootAndSpectator (c : Cut G) (x : V) [NeZero D] (H : Finset V)
    (hD : 1 < D) (hp : 2 ≤ p) :=
  FreshLabels c x D × BoundaryIndex (checkerboardMixedHaarList c x H hD hp)

private abbrev ExteriorOld (c : Cut G) (x : V) (D : ℕ) :=
  (v : ChildExterior c x) → ChildOldAt c x v.val → Fin D

def numberedMixedBornIndex [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p) :
    JointRetainedLabels c x H D p ≃ MixedRootAndSpectator c x H hD hp × ExteriorOld c x D :=
  ((checkerboardMixedRetainedIndex c x H hD hp).prodCongr
      (checkerboardMovedExteriorFreshIndex c x hx)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)))

local instance (c : Cut G) (x : V) : Fintype (ExteriorOld c x D) := Fintype.ofFinite _

/-- The actual Born cavity keeps precisely its full fresh input and mixed
numbered spectator rows. All measured physical and exterior bath slots
are traced out. -/
def checkerboardNumberedMixedBornMarginal [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) :
    Matrix (MixedRootAndSpectator c x H hD hp) (MixedRootAndSpectator c x H hD hp) ℂ :=
  let B := checkerboardJointSharpBornState c x hx A H U h
  let e := numberedMixedBornIndex c x hx H hD hp
  partialTraceRight (B.submatrix e.symm e.symm)

/-- Joint mixed spectator compression is a positive trace-preserving
reduction of the actual augmented child cavity. -/
theorem checkerboardNumberedMixedBornMarginal_properties [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let B := checkerboardNumberedMixedBornMarginal c x hx A H U h hD hp
    B.PosSemidef ∧ B.trace = (d.augmentedState (bornDefectRows A H h) U S).trace := by
  intro d S B
  let e := numberedMixedBornIndex c x hx H hD hp
  let X := checkerboardJointSharpBornState c x hx A H U h
  have hX := checkerboardJointSharpBornState_properties c x hx A H U h
  change (partialTraceRight (X.submatrix e.symm e.symm)).PosSemidef ∧ _
  refine ⟨(hX.1.submatrix e.symm).partialTraceRight, ?_⟩
  change (partialTraceRight (X.submatrix e.symm e.symm)).trace = _
  rw [trace_partialTraceRight, trace_submatrix_equiv]
  exact hX.2

local instance (c : Cut G) (x : V) : DecidableEq (FreshLabels c x D) := Classical.decEq _

/-- The fixed-covariance mixed Wick estimate on the actual normalized
Born cavity with all measured physical slots jointly compressed. The
trace factor keeps the full fresh input and the estimate uses the
native independent spectator Haar law. -/
theorem checkerboardNumberedMixedBorn_Wick_bound [NeZero D] {k : ℕ} [NeZero k]
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U : Finset V) (h : H → Fin p) (hD : 1 < D) (hp : 2 ≤ p)
    (cov : FreshLabels c x D → ℝ) (Δ : Matrix (FreshLabels c x D) (FreshLabels c x D) ℂ)
    (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (T : Matrix (MixedRootAndSpectator c x H hD hp) (MixedRootAndSpectator c x H hD hp) ℂ)
    (hc₀ : ∀ i, 0 ≤ cov i) (hc₁ : ∀ i, cov i ≤ 1)
    (S : ℝ) (hS : (k : ℝ) * (∑ i, (1 - cov i)) ≤ S) :
    let es := checkerboardMixedHaarList c x H hD hp
    let number := checkerboardBoundarySampleInv es ∘ checkerboardMixedHaarNumbering c x H hD hp
    let ν := checkerboardMixedSpectatorHaarLaw c x H D p
    let ρ := boundaryHaar es
    let B := checkerboardNumberedMixedBornMarginal c x hx A H U h hD hp
    let A₀ := checkerboardWhitenedInput cov Δ
    let T' (W : BoundarySample es) (a : BoundaryDirection es) :=
      checkerboardWhitenedInput cov (checkerboardSpectatorCoefficient es T W a)
    let B' (W : BoundarySample es) (a : BoundaryDirection es) :=
      checkerboardWhitenedInput cov (checkerboardSpectatorCoefficient es B W a)
    let M (W : BoundarySample es) := ∑ a, ∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput (T' W a) g) *
        Matrix.tracelessPart (deletionRowOutput (B' W a) g)).trace ∂law (Fin k × FreshLabels c x D)
    Integrable (M ∘ number) ν ∧
      ‖∫ Q, M (number Q) ∂ν‖ ≤ (1 - ((k : ℝ) ^ 2)⁻¹) *
        ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
          (Real.sqrt (∫ W, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es T W a) ∂ρ) *
            (Real.sqrt (FrontierHaar.boundaryFactor es) *
              (checkerboardWhitenedInput cov (partialTraceRight B)).trace.re))) := by
  intro es number ν ρ B A₀ T' B' M
  have hLaw : MeasurePreserving number ν ρ :=
    checkerboardMixedHaarAdjointNumbering_measurePreserving c x H hD hp
  have hB : B.PosSemidef := (checkerboardNumberedMixedBornMarginal_properties c x hx A H U h hD hp).1
  obtain ⟨hInt, hBound⟩ := checkerboardSignedWick_ray_spectator_bound (k := k)
    es cov Δ hΔ htrace T B hB hc₀ hc₁ S hS
  change Integrable M ρ at hInt
  refine ⟨hLaw.integrable_comp_of_integrable hInt, ?_⟩
  have hMeas : AEStronglyMeasurable M (Measure.map number ν) := hLaw.map_eq.symm ▸ hInt.aestronglyMeasurable
  have hEq := integral_map hLaw.aemeasurable hMeas
  rw [hLaw.map_eq] at hEq
  rw [← hEq]
  exact hBound

end PEPSProofs.ReadoutBorn
