import PEPSProofs.CheckerboardMixedSpectatorReadout

/-! Exact transport of the indexed spectator probe into mixed numbered rows. -/

open Matrix
open scoped Matrix BigOperators Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierFive.Cut (AtVertex)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction observable)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem indexedObservable_sigma_entry {ι S : Type*} [Fintype ι] [Fintype S]
    {E : S → Type*} [∀ v, Fintype (E v)] (e : ι ≃ Sigma E)
    (j : ι → Direction D) (a b : (v : S) → E v → Fin D) :
    indexedObservable j (fun i ↦ a (e i).1 (e i).2) (fun i ↦ b (e i).1 (e i).2) =
      ∏ v, indexedObservable (fun i ↦ j (e.symm ⟨v, i⟩)) (a v) (b v) := by
  change (∏ i, observable (j i) (a (e i).1 (e i).2) (b (e i).1 (e i).2)) = _
  rw [← e.symm.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  change (∏ i : E v, observable _ _ _) = ∏ i : E v, observable _ _ _
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact congrArg₂ (observable (j (e.symm ⟨v, i⟩)))
    (congrArg (fun z : Sigma E ↦ a z.1 z.2) (e.apply_symm_apply ⟨v, i⟩))
    (congrArg (fun z : Sigma E ↦ b z.1 z.2) (e.apply_symm_apply ⟨v, i⟩))

private theorem mul_prod_eq_prod_of_pointwise {S : Type*} [Fintype S]
    (bath selected probe : S → ℂ) (actual : ℂ)
    (hActual : actual = ∏ v, selected v) (hProbe : ∀ v, probe v = bath v * selected v) :
    (∏ v, bath v) * actual = ∏ v, probe v := by
  rw [hActual, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ (hProbe v).symm

abbrev CheckerboardOldSpectator (c : Cut G) (x : V) :=
  (checkerboardSpectatorCut c x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

omit [Fintype V] [DecidableRel G.Adj] in
private theorem oldSpectatorParent_mem (c : Cut G) (x : V) (v : CheckerboardOldSpectator c x) :
    v.val.val ∈ c.selectedEndpoints :=
  Finset.mem_of_mem_erase (Eq.mp
    (congrArg (fun s : Finset V ↦ v.val.val ∈ s) (checkerboardSpectatorCut_endpoints c x)) v.property)

/-- Every surviving spectator is one of the original selected endpoints. -/
abbrev checkerboardOldSpectatorParent (c : Cut G) (x : V) (v : CheckerboardOldSpectator c x) :
    c.AugmentedSite c.selectedEndpoints :=
  ⟨(show c.Remaining from v.val), oldSpectatorParent_mem c x v⟩

private abbrev selectedFiberFintype (c : Cut G) (w : c.Remaining) :
    Fintype (c.ExposedSelected w) := inferInstance

local instance (c : Cut G) (x : V) (v : CheckerboardOldSpectator c x) : Fintype (c.ExposedSelected v.val) :=
  selectedFiberFintype c (show c.Remaining from v.val)

/-- Read the actual old selected labels from the endpoint rows of the parent cut. -/
def checkerboardOldSpectatorLabels (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : (v : CheckerboardOldSpectator c x) → c.EndpointRows v.val D p) :
    c.OtherSelectedEdge x → Fin D :=
  fun i ↦
    let z := checkerboardNativeOtherSelectedIndex c x hx i
    (a z.1).2 z.2.val

private def localSelectedEntry (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (j : c.OtherSelectedEdge x → Direction D)
    (a b : (v : CheckerboardOldSpectator c x) → c.EndpointRows v.val D p)
    (v : CheckerboardOldSpectator c x) : ℂ :=
  let label (i : c.ExposedSelected v.val) := j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩)
  indexedObservable label (fun i ↦ (a v).2 i.val) (fun i ↦ (b v).2 i.val)

set_option maxHeartbeats 500000 in
private theorem indexed_eq_product (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (j : c.OtherSelectedEdge x → Direction D)
    (a b : (v : CheckerboardOldSpectator c x) → c.EndpointRows v.val D p) :
    indexedObservable j (checkerboardOldSpectatorLabels c x hx a) (checkerboardOldSpectatorLabels c x hx b) =
      ∏ v, localSelectedEntry c x hx j a b v := by
  let row (r : (v : CheckerboardOldSpectator c x) → c.EndpointRows v.val D p)
      (v : CheckerboardOldSpectator c x) (i : c.ExposedSelected v.val) : Fin D := (r v).2 i.val
  exact indexedObservable_sigma_entry (checkerboardNativeOtherSelectedIndex c x hx) j (row a) (row b)

set_option maxHeartbeats 500000 in
/-- The actual indexed spectator observable and its identity baths form the
product of the mixed numbered probes at all surviving selected endpoints. -/
theorem checkerboardIndexedObservable_eq_numberedMixedProduct [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D)
    (a b : (v : CheckerboardOldSpectator c x) → c.EndpointRows v.val D p) :
    (∏ v, checkerboardMixedBathIdentityAt c H (checkerboardOldSpectatorParent c x v) (a v) (b v)) *
        indexedObservable j (checkerboardOldSpectatorLabels c x hx a) (checkerboardOldSpectatorLabels c x hx b) =
      ∏ v, checkerboardNumberedMixedProbeAt c H hD hp (checkerboardOldSpectatorParent c x v)
        (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩)) (a v) (b v) := by
  refine mul_prod_eq_prod_of_pointwise _ (localSelectedEntry c x hx j a b) _ _ (indexed_eq_product c x hx j a b) ?_
  intro v
  exact checkerboardNumberedMixedProbeAt_apply c H hD hp (checkerboardOldSpectatorParent c x v)
    (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩)) (a v) (b v)

private theorem trace_mul_submatrix_symm {J K : Type*} [Fintype J] [Fintype K]
    (e : J ≃ K) (B : Matrix K K ℂ) (F : Matrix J J ℂ) :
    (B.submatrix e e * F).trace = (B * F.submatrix e.symm e.symm).trace := by
  rw [← trace_submatrix_equiv e (B * F.submatrix e.symm e.symm),
    ← submatrix_mul_equiv _ _ e e e, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

set_option maxHeartbeats 650000 in
/-- The actual signed readout of a grouped child cavity is its trace pairing
with the native lifted indexed probe, including at the mixed Haar draws. -/
theorem checkerboardGroupedChild_readRight_trace_pairing (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (j : c.OtherSelectedEdge x → Direction D) (F : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ)
    (B : Matrix ((c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p)
      ((c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p) ℂ) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := d.augmentedRegisterEquiv (D := D) (p := p) S
    let g := (checkerboardChildReadoutIndex (D := D) (p := p) c x hx S).trans e
    let O := (F ⊗ₖ indexedObservable j) ⊗ₖ (1 : Matrix
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p)
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p) ℂ)
    let T := checkerboardChildMarginal c x hx (partialTraceRight (B.submatrix e e))
    (readRight T (indexedObservable j) * F).trace = (B * O.submatrix g.symm g.symm).trace := by
  classical
  intro d S e g O T
  have hT : T = partialTraceRight (B.submatrix g g) := by
    ext a b
    simp only [T, checkerboardChildMarginal, partialTraceRight_apply, submatrix_apply, Fintype.sum_prod_type]
    rfl
  rw [hT, ← Cut.trace_tensor_observable, trace_partialTraceRight_mul]
  exact trace_mul_submatrix_symm g B O

private abbrev TransportChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private abbrev TransportGroupedLabels (c : Cut G) (x : V) (D p : ℕ) :=
  (c.fullDeletion x).GroupedLabels (checkerboardSpectatorCut c x).selectedEndpoints D p

omit [Fintype V] [DecidableRel G.Adj] in
private theorem oldSpectator_ne_root (c : Cut G) (x : V) (v : CheckerboardOldSpectator c x) :
    v.val.val ≠ x :=
  (Finset.mem_erase.mp (Eq.mp (congrArg (fun s : Finset V ↦ v.val.val ∈ s)
    (checkerboardSpectatorCut_endpoints c x)) v.property)).1

private def oldSpectatorInChild (c : Cut G) (x : V) (v : CheckerboardOldSpectator c x) :
    TransportChildSpectator c x :=
  ⟨⟨v.val.val, fun h ↦ (Finset.mem_insert.mp h).elim (oldSpectator_ne_root c x v) v.val.property⟩, v.property⟩

/-- Restrict a grouped child row to the actual old physical and virtual
row at each spectator. The spectator's newly exposed legs stay separate. -/
def checkerboardGroupedOldSpectatorRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : TransportGroupedLabels c x D p) (v : CheckerboardOldSpectator c x) : c.EndpointRows v.val D p :=
  let w := oldSpectatorInChild c x v
  (c.spectatorChildRows (D := D) (p := p) (c.fullDeletion x) x hx rfl w.val (a.1 w)).1

omit [Fintype V] [DecidableRel G.Adj] in
private theorem groupedBoundary_entry (d : Cut G) (S : Finset V) (a : d.GroupedLabels S D p)
    (v : d.AugmentedSite S) (i : d.ExposedAt v.val) :
    ((d.augmentedRegisterEquiv (D := D) (p := p) S).symm a).1 i.val = (a.1 v).2 i := by
  exact congrArg (fun z : d.GroupedLabels S D p ↦ (z.1 v).2 i)
    ((d.augmentedRegisterEquiv (D := D) (p := p) S).apply_symm_apply a)

set_option maxHeartbeats 650000 in
/-- The grouped child chart reads each surviving selected leg from the
same native old spectator row as the actual signed coefficient. -/
theorem checkerboardGroupedChild_oldSelectedLabels (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : TransportGroupedLabels c x D p) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := (checkerboardChildReadoutIndex (D := D) (p := p) c x hx S).trans
      ((c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S)
    (e.symm a).1.2 = checkerboardOldSpectatorLabels c x hx (checkerboardGroupedOldSpectatorRows c x hx a) := by
  intro S e
  funext i
  let d := c.fullDeletion x
  let z := checkerboardNativeOtherSelectedIndex c x hx i
  let v := oldSpectatorInChild c x z.1
  let k := (c.deletionSelectedOtherEquiv x hx).symm i
  have hOldEdge : z.2.val.val.val = i.val.val.val := rfl
  have hIncident : AtVertex v.val.val k.val.val.val := by
    change AtVertex z.1.val.val i.val.val.val
    rw [← hOldEdge]
    exact (congrArg (fun w : c.Remaining ↦ AtVertex w.val z.2.val.val.val) z.2.val.property).mp
      (c.exposedEndpoint_incident z.2.val.val)
  let f : d.ExposedAt v.val := ⟨k.val.val, d.exposedEndpoint_eq_of_incident v.val k.val.val hIncident⟩
  have hGroup := groupedBoundary_entry d S a v f
  exact hGroup

set_option maxHeartbeats 650000 in
/-- In the actual grouped cavity coordinates, the signed indexed probe
with its mixed spectator baths is the product of numbered local probes. -/
theorem checkerboardGroupedChild_eq_numberedMixedProduct [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D) (a b : TransportGroupedLabels c x D p) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := (checkerboardChildReadoutIndex (D := D) (p := p) c x hx S).trans
      ((c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S)
    let a₀ := checkerboardGroupedOldSpectatorRows c x hx a
    let b₀ := checkerboardGroupedOldSpectatorRows c x hx b
    (∏ v, checkerboardMixedBathIdentityAt c H (checkerboardOldSpectatorParent c x v) (a₀ v) (b₀ v)) *
        indexedObservable j (e.symm a).1.2 (e.symm b).1.2 =
      ∏ v, checkerboardNumberedMixedProbeAt c H hD hp (checkerboardOldSpectatorParent c x v)
        (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩)) (a₀ v) (b₀ v) := by
  intro S e a₀ b₀
  rw [checkerboardGroupedChild_oldSelectedLabels c x hx a, checkerboardGroupedChild_oldSelectedLabels c x hx b]
  exact checkerboardIndexedObservable_eq_numberedMixedProduct c x hx H hD hp j a₀ b₀


/-- Relabel the fresh, selected, traced and physical slots as grouped child rows. -/
abbrev checkerboardGroupedChildReadoutIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) (D p : ℕ) :=
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  (checkerboardChildReadoutIndex (D := D) (p := p) c x hx S).trans
    ((c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem oldSpectatorExposed_not_root (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (v : CheckerboardOldSpectator c x) (i : c.ExposedAt v.val) : ¬ AtVertex x i.val.val := by
  intro hi
  have he := c.exposedEndpoint_eq_of_incident (⟨x, hx⟩ : c.Remaining) i.val hi
  exact oldSpectator_ne_root c x v (congrArg Subtype.val (i.property.symm.trans he))

private def oldTracedEdge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (v : CheckerboardOldSpectator c x) (i : c.ExposedTraced v.val) : c.OtherTracedEdge x :=
  ⟨⟨i.val.val, oldSpectatorExposed_not_root c x hx v i.val⟩, i.property⟩

set_option maxHeartbeats 650000 in
private theorem groupedTraced_entry (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : TransportGroupedLabels c x D p) (v : CheckerboardOldSpectator c x)
    (i : c.ExposedTraced v.val) :
    ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).2.1 (oldTracedEdge c x hx v i) =
      (checkerboardGroupedOldSpectatorRows c x hx a v).2 i.val := by
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let w := oldSpectatorInChild c x v
  let b : d.BoundaryEdge := ⟨i.val.val.val, (Cut.boundary_after_insert c d x hx rfl i.val.val.val).2
    (Or.inl ⟨i.val.val.property, oldSpectatorExposed_not_root c x hx v i.val⟩)⟩
  have hi : AtVertex w.val.val b.val :=
    (congrArg (fun u : c.Remaining ↦ AtVertex u.val i.val.val.val) i.val.property).mp
      (c.exposedEndpoint_incident i.val.val)
  let f : d.ExposedAt w.val := ⟨b, d.exposedEndpoint_eq_of_incident w.val b hi⟩
  exact groupedBoundary_entry d S a w f

private theorem groupedPhysical_entry (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : TransportGroupedLabels c x D p) (v : CheckerboardOldSpectator c x) :
    ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).2.2 (oldSpectatorInChild c x v) =
      (checkerboardGroupedOldSpectatorRows c x hx a v).1 := rfl

private def exteriorSharpBathEq (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V)
    (a b : TransportGroupedLabels c x D p) : Prop :=
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let e := checkerboardGroupedChildReadoutIndex c x hx D p
  (∀ i : c.OtherTracedEdge x, (c.exposedEndpoint i.val.val).val ∉ S → (e.symm a).2.1 i = (e.symm b).2.1 i) ∧
    ∀ v : CheckerboardOldSpectator c x, v.val.val ∈ H →
      (checkerboardGroupedOldSpectatorRows c x hx a v).1 = (checkerboardGroupedOldSpectatorRows c x hx b v).1

private def mixedLocalBathEq (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V)
    (a b : TransportGroupedLabels c x D p) (v : CheckerboardOldSpectator c x) : Prop :=
  let a₀ := checkerboardGroupedOldSpectatorRows c x hx a v
  let b₀ := checkerboardGroupedOldSpectatorRows c x hx b v
  (fun i : c.ExposedTraced v.val ↦ a₀.2 i.val) = (fun i : c.ExposedTraced v.val ↦ b₀.2 i.val) ∧
    (v.val.val ∈ H ∨ a₀.1 = b₀.1)

set_option maxHeartbeats 700000 in
private theorem fullBathEq_iff (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V)
    (a b : TransportGroupedLabels c x D p) :
    ((checkerboardGroupedChildReadoutIndex c x hx D p).symm a).2 = ((checkerboardGroupedChildReadoutIndex c x hx D p).symm b).2 ↔
      exteriorSharpBathEq c x hx H a b ∧ ∀ v, mixedLocalBathEq c x hx H a b v := by
  classical
  let e := checkerboardGroupedChildReadoutIndex c x hx D p
  constructor
  · intro h
    have ht := congrArg Prod.fst h
    have hp := congrArg Prod.snd h
    have hpV (v : CheckerboardOldSpectator c x) := (groupedPhysical_entry c x hx a v).symm.trans
      ((congrFun hp (oldSpectatorInChild c x v)).trans (groupedPhysical_entry c x hx b v))
    refine ⟨⟨fun i _ ↦ congrFun ht i, fun v _ ↦ hpV v⟩, fun v ↦ ⟨?_, Or.inr (hpV v)⟩⟩
    funext i
    exact (groupedTraced_entry c x hx a v i).symm.trans
      ((congrFun ht (oldTracedEdge c x hx v i)).trans (groupedTraced_entry c x hx b v i))
  · rintro ⟨⟨hExt, hSharp⟩, hLocal⟩
    apply Prod.ext
    · funext i
      by_cases hi : (c.exposedEndpoint i.val.val).val ∈ (checkerboardSpectatorCut c x).selectedEndpoints
      · let v : CheckerboardOldSpectator c x := ⟨c.exposedEndpoint i.val.val, hi⟩
        let k : c.ExposedTraced v.val := ⟨⟨i.val.val, rfl⟩, i.property⟩
        exact (groupedTraced_entry c x hx a v k).trans
          ((congrFun (hLocal v).1 k).trans (groupedTraced_entry c x hx b v k).symm)
      · exact hExt i hi
    · funext w
      let v : CheckerboardOldSpectator c x := ⟨c.beforeDeletion (c.fullDeletion x) x rfl w.val, w.property⟩
      have hv : (checkerboardGroupedOldSpectatorRows c x hx a v).1 =
          (checkerboardGroupedOldSpectatorRows c x hx b v).1 :=
        (hLocal v).2.elim (hSharp v) id
      exact (groupedPhysical_entry c x hx a v).trans (hv.trans (groupedPhysical_entry c x hx b v).symm)

private noncomputable def bathIndicator (P : Prop) : ℂ := by
  classical
  exact if P then 1 else 0

private theorem bathIndicator_true {P : Prop} (h : P) : bathIndicator P = 1 := by
  simp only [bathIndicator, h, ite_true]

private theorem bathIndicator_false {P : Prop} (h : ¬ P) : bathIndicator P = 0 := by
  simp only [bathIndicator, h, ite_false]

private theorem bathIndicator_factor {S : Type*} [Fintype S] {eq exterior : Prop}
    (P : S → Prop) (bath : S → ℂ) (hBath : ∀ v, bath v = bathIndicator (P v))
    (h : eq ↔ exterior ∧ ∀ v, P v) : bathIndicator eq = bathIndicator exterior * ∏ v, bath v := by
  classical
  by_cases he : exterior
  · rw [bathIndicator_true he, one_mul]
    by_cases hp : ∀ v, P v
    · rw [bathIndicator_true (h.mpr ⟨he, hp⟩)]
      simp only [hBath, fun v ↦ bathIndicator_true (hp v), Finset.prod_const_one]
    · have hn : ¬ eq := fun heq ↦ hp (h.mp heq).2
      push Not at hp
      obtain ⟨v, hv⟩ := hp
      rw [bathIndicator_false hn, Finset.prod_eq_zero (Finset.mem_univ v) ((hBath v).trans (bathIndicator_false hv))]
  · rw [bathIndicator_false he, zero_mul, bathIndicator_false (fun heq ↦ he (h.mp heq).1)]

/-- The identity bath on old exterior labels and the sharp physical slots. -/
def checkerboardExteriorSharpBathEntry (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V)
    (a b : TransportGroupedLabels c x D p) : ℂ := bathIndicator (exteriorSharpBathEq c x hx H a b)

set_option maxHeartbeats 650000 in
private theorem fullBathEntry_eq (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V)
    (a b : TransportGroupedLabels c x D p) :
    let e := checkerboardGroupedChildReadoutIndex c x hx D p
    let a₀ := checkerboardGroupedOldSpectatorRows c x hx a
    let b₀ := checkerboardGroupedOldSpectatorRows c x hx b
    bathIndicator ((e.symm a).2 = (e.symm b).2) = checkerboardExteriorSharpBathEntry c x hx H a b *
      ∏ v, checkerboardMixedBathIdentityAt c H (checkerboardOldSpectatorParent c x v) (a₀ v) (b₀ v) := by
  intro e a₀ b₀
  let P := mixedLocalBathEq c x hx H a b
  let bath (v : CheckerboardOldSpectator c x) := checkerboardMixedBathIdentityAt c H
    (checkerboardOldSpectatorParent c x v) (a₀ v) (b₀ v)
  have hEntry (v : CheckerboardOldSpectator c x) : bath v = bathIndicator (P v) := by
    classical
    by_cases hp : P v
    · rw [bathIndicator_true hp]
      exact ite_eq_left hp
    · rw [bathIndicator_false hp]
      exact ite_eq_right hp
  exact bathIndicator_factor P bath hEntry (fullBathEq_iff c x hx H a b)

set_option maxHeartbeats 850000 in
/-- The grouped probe from the signed readout contains the numbered mixed
spectator product, the fresh matrix, and the remaining identity bath. -/
theorem checkerboardGroupedChild_liftedProbe_entry [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D) (F : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ)
    (a b : TransportGroupedLabels c x D p) :
    let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := checkerboardGroupedChildReadoutIndex c x hx D p
    let O := (F ⊗ₖ indexedObservable j) ⊗ₖ (1 : Matrix
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p)
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p) ℂ)
    let a₀ := checkerboardGroupedOldSpectatorRows c x hx a
    let b₀ := checkerboardGroupedOldSpectatorRows c x hx b
    O.submatrix e.symm e.symm a b = F (e.symm a).1.1 (e.symm b).1.1 *
        checkerboardExteriorSharpBathEntry c x hx H a b *
      ∏ v, checkerboardNumberedMixedProbeAt c H hD hp (checkerboardOldSpectatorParent c x v)
        (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩)) (a₀ v) (b₀ v) := by
  classical
  intro d S e O a₀ b₀
  change (F (e.symm a).1.1 (e.symm b).1.1 * indexedObservable j (e.symm a).1.2 (e.symm b).1.2) *
    (1 : Matrix ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p)
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p) ℂ) (e.symm a).2 (e.symm b).2 = _
  have hOne : (1 : Matrix ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p)
      ((c.OtherTracedEdge x → Fin D) × d.AugmentedRows S p) ℂ) (e.symm a).2 (e.symm b).2 =
      bathIndicator ((e.symm a).2 = (e.symm b).2) := by
    by_cases h : (e.symm a).2 = (e.symm b).2
    · rw [Matrix.one_apply, ite_eq_left h, bathIndicator_true h]
    · rw [Matrix.one_apply, ite_eq_right h, bathIndicator_false h]
  rw [hOne, fullBathEntry_eq]
  have hProd := checkerboardGroupedChild_eq_numberedMixedProduct c x hx H hD hp j a b
  dsimp only at hProd
  rw [← hProd]
  ac_rfl


set_option maxHeartbeats 650000 in
/-- At any draw of the mixed Haar rotations, the actual signed readout
pairs the grouped cavity with the exact product of the numbered probes
and the remaining identity bath. -/
theorem checkerboardGroupedChild_readRight_numberedProduct [NeZero D]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (hD : 1 < D) (hp : 2 ≤ p)
    (j : c.OtherSelectedEdge x → Direction D) (F : Matrix (c.FreshEdge x → Fin D) (c.FreshEdge x → Fin D) ℂ)
    (B : Matrix (TransportGroupedLabels c x D p) (TransportGroupedLabels c x D p) ℂ) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let e := (c.fullDeletion x).augmentedRegisterEquiv (D := D) (p := p) S
    let g := checkerboardGroupedChildReadoutIndex c x hx D p
    let T := checkerboardChildMarginal c x hx (partialTraceRight (B.submatrix e e))
    let P : Matrix (TransportGroupedLabels c x D p) (TransportGroupedLabels c x D p) ℂ :=
      Matrix.of fun a b ↦
        let a₀ := checkerboardGroupedOldSpectatorRows c x hx a
        let b₀ := checkerboardGroupedOldSpectatorRows c x hx b
        F (g.symm a).1.1 (g.symm b).1.1 * checkerboardExteriorSharpBathEntry c x hx H a b *
          ∏ v, checkerboardNumberedMixedProbeAt c H hD hp (checkerboardOldSpectatorParent c x v)
            (fun i ↦ j ((checkerboardNativeOtherSelectedIndex c x hx).symm ⟨v, i⟩)) (a₀ v) (b₀ v)
    (readRight T (indexedObservable j) * F).trace = (B * P).trace := by
  intro S e g T P
  rw [checkerboardGroupedChild_readRight_trace_pairing c x hx j F B]
  congr 2
  ext a b
  exact checkerboardGroupedChild_liftedProbe_entry c x hx H hD hp j F a b

end PEPSProofs.ReadoutBorn
