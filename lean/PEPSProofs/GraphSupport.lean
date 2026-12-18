import PEPSProofs.GraphPartial

/-! # The support of a partial contraction

An inactive site contributes the virtual identity. On an edge touching an inactive
site the ket and bra labels must coincide. Edges with two inactive endpoints then
contribute a power of the bond dimension that cancels in the normalized contraction.
-/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix ComplexConjugate

namespace PEPSProofs

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- An edge belongs to the support if at least one endpoint is active. -/
abbrev edgeTouches (U : Finset V) (e : Edge G) : Prop := e.1.1 ∈ U ∨ e.1.2 ∈ U

/-- The edges on which ket and bra labels remain independent in the local contraction. -/
abbrev edgeInside (U : Finset V) (e : Edge G) : Prop := e.1.1 ∈ U ∧ e.1.2 ∈ U

abbrev TouchEdge (G : SimpleGraph V) (U : Finset V) := {e : Edge G // edgeTouches U e}

private abbrev OutsideEdge (G : SimpleGraph V) (U : Finset V) := {e : Edge G // ¬edgeTouches U e}

/-- Each incident half-edge of an active site lies on a support edge. -/
def incidentToTouch {U : Finset V} (v : U) (e : IncidentEdge G v.1) : TouchEdge G U :=
  ⟨e.1, by
    rcases e.2 with h | h
    · exact Or.inl (h.symm ▸ v.2)
    · exact Or.inr (h.symm ▸ v.2)⟩

/-- Build a site's virtual index from the labels on the support edges. -/
def atSupport {U : Finset V} (v : U) (config : TouchEdge G U → Fin D) : SiteIndex G D v.1 :=
  fun e => config (incidentToTouch v e)

/-- An identification of the active sites and their incident edges. The graph outside the
support may have different vertices and edges. -/
structure SupportIncidenceIso {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph V) (U : Finset V) (H : SimpleGraph W) (S : Finset W) where
  site : U ≃ S
  edge : TouchEdge G U ≃ TouchEdge H S
  edge_inside : ∀ e, edgeInside U e.1 ↔ edgeInside S (edge e).1
  incident : ∀ v : U, IncidentEdge G v.1 ≃ IncidentEdge H (site v).1
  incident_comm : ∀ (v : U) (e : IncidentEdge G v.1),
    edge (incidentToTouch v e) = incidentToTouch (site v) (incident v e)

private noncomputable def supportSiteProduct (A : SiteRows G D p) (U : Finset V)
    (x : TouchEdge G U → Fin D × Fin D) : ℂ :=
  ∏ v : U, activeGram A v.1 (atSupport v (fun e => (x e).1)) (atSupport v (fun e => (x e).2))

private noncomputable def supportWeight (A : SiteRows G D p) (U : Finset V)
    (x : TouchEdge G U → Fin D × Fin D) : ℂ := by
  classical
  exact if ∀ e : TouchEdge G U, ¬edgeInside U e.1 → (x e).1 = (x e).2 then
    supportSiteProduct A U x
  else 0

/-- The contraction using only edges incident to at least one active site. -/
noncomputable def supportContraction (A : SiteRows G D p) (U : Finset V) : ℂ :=
  ∑ x : TouchEdge G U → Fin D × Fin D, supportWeight A U x

private theorem activity_product_eq_support (A : SiteRows G D p) (U : Finset V)
    (x : Edge G → Fin D × Fin D) :
    (∏ v : V, activityOperators A U v (atSite v (fun e => (x e).1)) (atSite v (fun e => (x e).2))) =
      if ∀ e : Edge G, ¬edgeInside U e → (x e).1 = (x e).2 then
        supportSiteProduct A U (fun e => x e.1)
      else 0 := by
  classical
  let f (v : V) := activityOperators A U v (atSite v (fun e => (x e).1)) (atSite v (fun e => (x e).2))
  change (∏ v, f v) = _
  by_cases h : ∀ e : Edge G, ¬edgeInside U e → (x e).1 = (x e).2
  · rw [ite_eq_left h]
    have h_off (v : V) (hv : v ∉ U) : f v = 1 := by
      have h_local : atSite v (fun e => (x e).1) = atSite v (fun e => (x e).2) := by
        funext e
        exact h e.1 (fun he => e.2.elim (fun hv₁ => hv (hv₁ ▸ he.1)) (fun hv₂ => hv (hv₂ ▸ he.2)))
      simp only [f, activityOperators, hv, ite_false, Matrix.one_apply, h_local, ite_true]
    calc
      _ = ∏ v ∈ U, f v := (Finset.prod_subset U.subset_univ (fun v _ hv => h_off v hv)).symm
      _ = ∏ v : U, f v.1 := (Finset.prod_coe_sort (f := f) U).symm
      _ = _ := by
        unfold supportSiteProduct
        apply Finset.prod_congr rfl
        intro v _
        simp only [f, activityOperators, v.2, ite_true]
        rfl
  · rw [ite_eq_right h]
    obtain ⟨e, he⟩ := not_forall.mp h
    obtain ⟨h_out, h_labels⟩ := not_imp.mp he
    obtain ⟨v, hv, h_inc⟩ : ∃ v, v ∉ U ∧ (e.1.1 = v ∨ e.1.2 = v) := by
      by_cases h_left : e.1.1 ∈ U
      · exact ⟨e.1.2, fun h_right => h_out ⟨h_left, h_right⟩, Or.inr rfl⟩
      · exact ⟨e.1.1, h_left, Or.inl rfl⟩
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    have h_local : atSite v (fun e => (x e).1) ≠ atSite v (fun e => (x e).2) := by
      intro h_eq
      exact h_labels (congrFun h_eq (⟨e, h_inc⟩ : IncidentEdge G v))
    simp only [f, activityOperators, hv, ite_false, Matrix.one_apply, h_local]

private def splitSupportLabels (U : Finset V) (D : ℕ) :
    (Edge G → Fin D × Fin D) ≃ (TouchEdge G U → Fin D × Fin D) × (OutsideEdge G U → Fin D × Fin D) :=
  Equiv.piEquivPiSubtypeProd (edgeTouches U) (fun _ => Fin D × Fin D)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitSupportLabels_symm_touch (U : Finset V)
    (x : (TouchEdge G U → Fin D × Fin D) × (OutsideEdge G U → Fin D × Fin D)) (e : TouchEdge G U) :
    (splitSupportLabels U D).symm x e.1 = x.1 e := by
  simp only [splitSupportLabels, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left e.2]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitSupportLabels_symm_outside (U : Finset V)
    (x : (TouchEdge G U → Fin D × Fin D) × (OutsideEdge G U → Fin D × Fin D)) (e : OutsideEdge G U) :
    (splitSupportLabels U D).symm x e.1 = x.2 e := by
  simp only [splitSupportLabels, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right e.2]

private noncomputable def diagonalLabelWeight {K : Type*} [Fintype K] (x : K → Fin D × Fin D) : ℂ := by
  classical
  exact if ∀ k, (x k).1 = (x k).2 then 1 else 0

private theorem sum_diagonalLabelWeight {K : Type*} [Fintype K] [DecidableEq K] (D : ℕ) :
    (∑ x : K → Fin D × Fin D, diagonalLabelWeight x) = (D : ℂ) ^ Fintype.card K := by
  classical
  let e := Equiv.arrowProdEquivProdArrow K (fun _ => Fin D) (fun _ => Fin D)
  calc
    _ = ∑ z : (K → Fin D) × (K → Fin D), if z.1 = z.2 then (1 : ℂ) else 0 := by
      apply Fintype.sum_equiv e
      intro x
      simp only [diagonalLabelWeight, e, Equiv.arrowProdEquivProdArrow_apply, ← funext_iff]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_ite_eq]
      simp

private theorem activity_product_split_support (A : SiteRows G D p) (U : Finset V)
    (x : (TouchEdge G U → Fin D × Fin D) × (OutsideEdge G U → Fin D × Fin D)) :
    (∏ v : V, activityOperators A U v
      (atSite v (fun e => ((splitSupportLabels U D).symm x e).1))
      (atSite v (fun e => ((splitSupportLabels U D).symm x e).2))) =
      supportWeight A U x.1 * diagonalLabelWeight x.2 := by
  classical
  have h_split :
      (∀ e : Edge G, ¬edgeInside U e →
        ((splitSupportLabels U D).symm x e).1 = ((splitSupportLabels U D).symm x e).2) ↔
      (∀ e : TouchEdge G U, ¬edgeInside U e.1 → (x.1 e).1 = (x.1 e).2) ∧
      (∀ e : OutsideEdge G U, (x.2 e).1 = (x.2 e).2) := by
    constructor
    · intro h
      refine ⟨fun e hn => ?_, fun e => ?_⟩
      · simpa only [splitSupportLabels_symm_touch] using h e.1 hn
      · simpa only [splitSupportLabels_symm_outside] using h e.1 (fun he => e.2 (Or.inl he.1))
    · rintro ⟨h_touch, h_outside⟩ e hn
      by_cases he : edgeTouches U e
      · rw [splitSupportLabels_symm_touch U x (⟨e, he⟩ : TouchEdge G U)]
        exact h_touch ⟨e, he⟩ hn
      · rw [splitSupportLabels_symm_outside U x (⟨e, he⟩ : OutsideEdge G U)]
        exact h_outside ⟨e, he⟩
  rw [activity_product_eq_support]
  simp only [h_split, supportWeight, diagonalLabelWeight, splitSupportLabels_symm_touch]
  split_ifs <;> simp_all

private theorem doubleContraction_eq_support (A : SiteRows G D p) (U : Finset V) :
    doubleContraction (activityOperators A U) =
      (D : ℂ) ^ Fintype.card (OutsideEdge G U) * supportContraction A U := by
  classical
  let f (x : Edge G → Fin D × Fin D) :=
    ∏ v : V, activityOperators A U v (atSite v (fun e => (x e).1)) (atSite v (fun e => (x e).2))
  let g (z : (Edge G → Fin D) × (Edge G → Fin D)) :=
    ∏ v : V, activityOperators A U v (atSite v z.1) (atSite v z.2)
  let e := Equiv.arrowProdEquivProdArrow (Edge G) (fun _ => Fin D) (fun _ => Fin D)
  calc
    _ = ∑ z : (Edge G → Fin D) × (Edge G → Fin D), g z := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ x : Edge G → Fin D × Fin D, f x := (Fintype.sum_equiv e f g (fun _ => rfl)).symm
    _ = ∑ z : (TouchEdge G U → Fin D × Fin D) × (OutsideEdge G U → Fin D × Fin D),
        supportWeight A U z.1 * diagonalLabelWeight z.2 :=
      (Fintype.sum_equiv (splitSupportLabels U D).symm _ f
        (fun z => (activity_product_split_support A U z).symm)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_diagonalLabelWeight]
      rw [← Finset.sum_mul, mul_comm]
      rfl

/-- The original normalized partial contraction equals the normalized support contraction.
Every edge with two inactive endpoints cancels against one factor of `D`. -/
theorem partialContraction_eq_support (A : SiteRows G D p) (U : Finset V) (hD : D ≠ 0) :
    partialContraction A U = (supportContraction A U).re / (D : ℝ) ^ Fintype.card (TouchEdge G U) := by
  have h_card : Fintype.card (Edge G) = Fintype.card (OutsideEdge G U) + Fintype.card (TouchEdge G U) := by
    rw [Fintype.card_subtype_compl]
    exact (Nat.sub_add_cancel (Fintype.card_subtype_le (edgeTouches U))).symm
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  rw [partialContraction, doubleContraction_eq_support, h_card, pow_add, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hD')

section Compare

variable {W : Type*} [Fintype W] [LinearOrder W] {H : SimpleGraph W} [DecidableRel H.Adj]
variable {U : Finset V} {S : Finset W}

private def incidentEdgeTouchEquiv (v : U) : IncidentEdge G v.1 ≃
    {e : TouchEdge G U // e.1.1.1 = v.1 ∨ e.1.1.2 = v.1} where
  toFun e := ⟨incidentToTouch v e, e.2⟩
  invFun e := ⟨e.1.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Construct a support identification from the active-site and edge bijections,
using the endpoint incidence condition to identify each site's virtual legs. -/
def SupportIncidenceIso.ofEdgeIncidence (site : U ≃ S) (edge : TouchEdge G U ≃ TouchEdge H S)
    (h_inside : ∀ e, edgeInside U e.1 ↔ edgeInside S (edge e).1)
    (h_inc : ∀ (v : U) (e : TouchEdge G U),
      (e.1.1.1 = v.1 ∨ e.1.1.2 = v.1) ↔
        ((edge e).1.1.1 = (site v).1 ∨ (edge e).1.1.2 = (site v).1)) :
    SupportIncidenceIso G U H S where
  site := site
  edge := edge
  edge_inside := h_inside
  incident v := (incidentEdgeTouchEquiv v).trans
    ((edge.subtypeEquiv (h_inc v)).trans (incidentEdgeTouchEquiv (site v)).symm)
  incident_comm _ _ := rfl

/-- Copy active tensors to the identified sites, with the corresponding ordering
of their incident edges. The tensor data at inactive sites are filled with zero. -/
noncomputable def SupportIncidenceIso.transportRows (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D p) : SiteRows H D p :=
  fun w s η => if hw : w ∈ S then
    Equiv.piCongrLeft (fun w : S => Fin p → SiteIndex H D w.1 → ℂ) iso.site
      (fun v s η => A v.1 s (η ∘ iso.incident v)) ⟨w, hw⟩ s η
  else 0

omit [Fintype V] in
theorem SupportIncidenceIso.transportRows_apply (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D p) (v : U) (s : Fin p) (η : SiteIndex G D v.1) :
    iso.transportRows A (iso.site v).1 s (η ∘ (iso.incident v).symm) = A v.1 s η := by
  simp [SupportIncidenceIso.transportRows, (iso.site v).2, Equiv.piCongrLeft_apply_apply, Function.comp_def]

/-- Reindexing the active sites and support edges preserves the support contraction. -/
theorem supportContraction_congr (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D p) (B : SiteRows H D p)
    (h_rows : ∀ (v : U) (s : Fin p) (η : SiteIndex G D v.1),
      B (iso.site v).1 s (η ∘ (iso.incident v).symm) = A v.1 s η) :
    supportContraction A U = supportContraction B S := by
  classical
  unfold supportContraction
  apply Fintype.sum_equiv (Equiv.arrowCongr iso.edge (Equiv.refl (Fin D × Fin D)))
  intro x
  let y (e : TouchEdge H S) := x (iso.edge.symm e)
  change supportWeight A U x = supportWeight B S y
  have h_boundary :
      (∀ e : TouchEdge G U, ¬edgeInside U e.1 → (x e).1 = (x e).2) ↔
      (∀ e : TouchEdge H S, ¬edgeInside S e.1 → (y e).1 = (y e).2) := by
    constructor
    · intro hx e he
      apply hx (iso.edge.symm e)
      intro h_internal
      have h := (iso.edge_inside (iso.edge.symm e)).mp h_internal
      rw [Equiv.apply_symm_apply] at h
      exact he h
    · intro hy e he
      have h := hy (iso.edge e) (fun h_internal => he ((iso.edge_inside e).mpr h_internal))
      simpa only [y, Equiv.symm_apply_apply] using h
  have h_at (v : U) (proj : Fin D × Fin D → Fin D) :
      atSupport (iso.site v) (fun e => proj (y e)) =
        atSupport v (fun e => proj (x e)) ∘ (iso.incident v).symm := by
    funext e
    have h_edge := iso.incident_comm v ((iso.incident v).symm e)
    rw [Equiv.apply_symm_apply] at h_edge
    simp only [atSupport, y, Function.comp_apply, ← h_edge, Equiv.symm_apply_apply]
  have h_prod : supportSiteProduct A U x = supportSiteProduct B S y := by
    unfold supportSiteProduct
    apply Fintype.prod_equiv iso.site
    intro v
    rw [h_at v Prod.fst, h_at v Prod.snd]
    simp only [activeGram, Matrix.of_apply, h_rows]
  unfold supportWeight
  by_cases hx : ∀ e : TouchEdge G U, ¬edgeInside U e.1 → (x e).1 = (x e).2
  · rw [ite_eq_left hx, ite_eq_left (h_boundary.mp hx)]
    exact h_prod
  · rw [ite_eq_right hx, ite_eq_right (hx ∘ h_boundary.mpr)]

/-- The normalized partial contraction depends only on the supported incidence and the
active rows, expressed in the corresponding virtual bases. -/
theorem partialContraction_congr_support (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D p) (B : SiteRows H D p) (hD : D ≠ 0)
    (h_rows : ∀ (v : U) (s : Fin p) (η : SiteIndex G D v.1),
      B (iso.site v).1 s (η ∘ (iso.incident v).symm) = A v.1 s η) :
    partialContraction A U = partialContraction B S := by
  rw [partialContraction_eq_support A U hD, partialContraction_eq_support B S hD,
    supportContraction_congr iso A B h_rows, Fintype.card_congr iso.edge]

theorem partialContraction_transportRows (iso : SupportIncidenceIso G U H S)
    (A : SiteRows G D p) (hD : D ≠ 0) :
    partialContraction A U = partialContraction (iso.transportRows A) S :=
  partialContraction_congr_support iso A (iso.transportRows A) hD (iso.transportRows_apply A)

/-- A vertex bijection on guard sets containing the active sites and both endpoints of every
support edge. Adjacency is required only for pairs incident to an active vertex. -/
structure GuardedSupportTransport (G : SimpleGraph V) (U : Finset V) (H : SimpleGraph W)
    (S : Finset W) (P : Set V) (Q : Set W) where
  vertices : P ≃ Q
  source_active : ∀ v ∈ U, v ∈ P
  target_active : ∀ w ∈ S, w ∈ Q
  source_edges : ∀ e : TouchEdge G U, e.1.1.1 ∈ P ∧ e.1.1.2 ∈ P
  target_edges : ∀ e : TouchEdge H S, e.1.1.1 ∈ Q ∧ e.1.1.2 ∈ Q
  active_iff : ∀ v : P, v.1 ∈ U ↔ (vertices v).1 ∈ S
  adjacency_iff : ∀ a b : P, (a.1 ∈ U ∨ b.1 ∈ U) →
    (G.Adj a.1 b.1 ↔ H.Adj (vertices a).1 (vertices b).1)

namespace GuardedSupportTransport

variable {P : Set V} {Q : Set W}

def symm (iso : GuardedSupportTransport G U H S P Q) : GuardedSupportTransport H S G U Q P where
  vertices := iso.vertices.symm
  source_active := iso.target_active
  target_active := iso.source_active
  source_edges := iso.target_edges
  target_edges := iso.source_edges
  active_iff v := by simpa only [Equiv.apply_symm_apply] using (iso.active_iff (iso.vertices.symm v)).symm
  adjacency_iff a b ha := by
    have h_active_a : (iso.vertices.symm a).1 ∈ U ↔ a.1 ∈ S := by
      simpa only [Equiv.apply_symm_apply] using iso.active_iff (iso.vertices.symm a)
    have h_active_b : (iso.vertices.symm b).1 ∈ U ↔ b.1 ∈ S := by
      simpa only [Equiv.apply_symm_apply] using iso.active_iff (iso.vertices.symm b)
    simpa only [Equiv.apply_symm_apply] using
      (iso.adjacency_iff (iso.vertices.symm a) (iso.vertices.symm b)
        (ha.imp h_active_a.mpr h_active_b.mpr)).symm

private def leftVertex (iso : GuardedSupportTransport G U H S P Q) (e : TouchEdge G U) : P :=
  ⟨e.1.1.1, (iso.source_edges e).1⟩

private def rightVertex (iso : GuardedSupportTransport G U H S P Q) (e : TouchEdge G U) : P :=
  ⟨e.1.1.2, (iso.source_edges e).2⟩

omit [Fintype V] [DecidableRel G.Adj] [Fintype W] [DecidableRel H.Adj] in
private theorem adjImage (iso : GuardedSupportTransport G U H S P Q) (e : TouchEdge G U) :
    H.Adj (iso.vertices (iso.leftVertex e)).1 (iso.vertices (iso.rightVertex e)).1 :=
  (iso.adjacency_iff (iso.leftVertex e) (iso.rightVertex e) e.2).mp e.1.2.2

def edgeMap (iso : GuardedSupportTransport G U H S P Q) (e : TouchEdge G U) : TouchEdge H S :=
  ⟨Edge.ofAdj (iso.adjImage e), by
    have h_touch := e.2.imp (iso.active_iff (iso.leftVertex e)).mp (iso.active_iff (iso.rightVertex e)).mp
    rcases Edge.ofAdj_endpoints (iso.adjImage e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [edgeTouches, h1, h2] using h_touch
    · simpa only [edgeTouches, h1, h2] using h_touch.symm⟩

omit [Fintype V] [DecidableRel G.Adj] [Fintype W] [DecidableRel H.Adj] in
private theorem edgeMap_endpoints (iso : GuardedSupportTransport G U H S P Q) (e : TouchEdge G U) :
    ((iso.edgeMap e).1.1.1 = (iso.vertices (iso.leftVertex e)).1 ∧
      (iso.edgeMap e).1.1.2 = (iso.vertices (iso.rightVertex e)).1) ∨
    ((iso.edgeMap e).1.1.1 = (iso.vertices (iso.rightVertex e)).1 ∧
      (iso.edgeMap e).1.1.2 = (iso.vertices (iso.leftVertex e)).1) :=
  Edge.ofAdj_endpoints (iso.adjImage e)

omit [Fintype V] [DecidableRel G.Adj] [Fintype W] [DecidableRel H.Adj] in
private theorem edgeMap_symm_edgeMap (iso : GuardedSupportTransport G U H S P Q)
    (e : TouchEdge G U) : iso.symm.edgeMap (iso.edgeMap e) = e := by
  apply Subtype.ext
  apply Edge.ofAdj_eq_of_endpoints (iso.symm.adjImage (iso.edgeMap e)) e.1
  have h_back (w : Q) (z : P) (h : w.1 = (iso.vertices z).1) :
      (iso.vertices.symm w).1 = z.1 := by
    have h' : w = iso.vertices z := Subtype.ext h
    rw [h', Equiv.symm_apply_apply]
  rcases iso.edgeMap_endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h_back (iso.symm.leftVertex (iso.edgeMap e)) (iso.leftVertex e) h1,
      h_back (iso.symm.rightVertex (iso.edgeMap e)) (iso.rightVertex e) h2⟩
  · exact Or.inr ⟨h_back (iso.symm.leftVertex (iso.edgeMap e)) (iso.rightVertex e) h1,
      h_back (iso.symm.rightVertex (iso.edgeMap e)) (iso.leftVertex e) h2⟩

private def edgeEquiv (iso : GuardedSupportTransport G U H S P Q) : TouchEdge G U ≃ TouchEdge H S where
  toFun := iso.edgeMap
  invFun := iso.symm.edgeMap
  left_inv := iso.edgeMap_symm_edgeMap
  right_inv := iso.symm.edgeMap_symm_edgeMap

private def siteEquiv (iso : GuardedSupportTransport G U H S P Q) : U ≃ S where
  toFun v := ⟨(iso.vertices ⟨v.1, iso.source_active _ v.2⟩).1, (iso.active_iff _).mp v.2⟩
  invFun w := ⟨(iso.vertices.symm ⟨w.1, iso.target_active _ w.2⟩).1, (iso.symm.active_iff _).mp w.2⟩
  left_inv v := Subtype.ext (congrArg (fun x : P => x.1)
    (iso.vertices.symm_apply_apply ⟨v.1, iso.source_active _ v.2⟩))
  right_inv w := Subtype.ext (congrArg (fun x : Q => x.1)
    (iso.vertices.apply_symm_apply ⟨w.1, iso.target_active _ w.2⟩))

/-- Guarded vertex transport induces exactly the support incidence needed by the contraction. -/
def toSupportIncidenceIso (iso : GuardedSupportTransport G U H S P Q) :
    SupportIncidenceIso G U H S := by
  apply SupportIncidenceIso.ofEdgeIncidence iso.siteEquiv iso.edgeEquiv
  · intro e
    change (e.1.1.1 ∈ U ∧ e.1.1.2 ∈ U) ↔ ((iso.edgeMap e).1.1.1 ∈ S ∧ (iso.edgeMap e).1.1.2 ∈ S)
    have h_left : e.1.1.1 ∈ U ↔ (iso.vertices (iso.leftVertex e)).1 ∈ S :=
      iso.active_iff (iso.leftVertex e)
    have h_right : e.1.1.2 ∈ U ↔ (iso.vertices (iso.rightVertex e)).1 ∈ S :=
      iso.active_iff (iso.rightVertex e)
    rw [h_left, h_right]
    rcases iso.edgeMap_endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact and_comm
  · intro v e
    let a : P := ⟨v.1, iso.source_active _ v.2⟩
    change (e.1.1.1 = a.1 ∨ e.1.1.2 = a.1) ↔
      ((iso.edgeMap e).1.1.1 = (iso.vertices a).1 ∨ (iso.edgeMap e).1.1.2 = (iso.vertices a).1)
    have h_eq (b : P) : b.1 = a.1 ↔ (iso.vertices b).1 = (iso.vertices a).1 :=
      ⟨fun h => congrArg Subtype.val (congrArg iso.vertices (Subtype.ext h)),
        fun h => congrArg Subtype.val (iso.vertices.injective (Subtype.ext h))⟩
    rw [show e.1.1.1 = a.1 ↔ (iso.vertices (iso.leftVertex e)).1 = (iso.vertices a).1 from
        h_eq (iso.leftVertex e),
      show e.1.1.2 = a.1 ↔ (iso.vertices (iso.rightVertex e)).1 = (iso.vertices a).1 from
        h_eq (iso.rightVertex e)]
    rcases iso.edgeMap_endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact or_comm

end GuardedSupportTransport

end Compare

end PEPSProofs
