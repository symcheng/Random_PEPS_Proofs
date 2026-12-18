import PEPSProofs.FrontierGaussianReadout
import PEPSProofs.FrontierEndpointRotationLaw
import PEPSProofs.FrontierHaarBoundary
import PEPSProofs.FrontierInactiveReadout

/-! The initial frontier energy of the actual Gaussian cut. -/

open MeasureTheory
open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)
open scoped Matrix BigOperators Kronecker ComplexOrder Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive.Cut

open FrontierFiveBasis

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

/-- The surviving sites that carry at least one selected leg. -/
def selectedEndpoints (c : Cut G) : Finset V :=
  c.selected.image Prod.fst

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_selectedEndpoints (c : Cut G) (v : V) :
    v ∈ c.selectedEndpoints ↔ ∃ w, (v, w) ∈ c.selected := by
  constructor
  · rintro h
    obtain ⟨⟨x, w⟩, hx, rfl⟩ := Finset.mem_image.mp h
    exact ⟨w, hx⟩
  · rintro ⟨w, hw⟩
    exact Finset.mem_image.mpr ⟨(v, w), hw, rfl⟩

theorem selectedEndpoints_profile_pos (c : Cut G) (v : V) (hv : v ∈ c.selectedEndpoints) :
    0 < (c.profile v).1 := by
  obtain ⟨w, hw⟩ := (c.mem_selectedEndpoints v).1 hv
  exact Finset.card_pos.mpr ⟨w, mem_selectedAt.mpr hw⟩


private def incidentOfExposed (c : Cut G) (v : c.Remaining) (e : c.ExposedAt v) :
    IncidentEdge G v.val :=
  ⟨e.val.val, (congrArg (fun w : c.Remaining ↦ e.val.val.val.1 = w.val ∨
    e.val.val.val.2 = w.val) e.property).mp (c.exposedEndpoint_incident e.val)⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem exposed_neighbor_removed (c : Cut G) (v : c.Remaining) (e : c.ExposedAt v) :
    (c.incidentOfExposed v e).other ∈ c.removed := by
  unfold IncidentEdge.other
  change (if e.val.val.val.1 = v.val then e.val.val.val.2 else e.val.val.val.1) ∈ c.removed
  have h := (c.incidentOfExposed v e).property
  by_cases he : e.val.val.val.1 = v.val
  · have ha : e.val.val.val.1 ∉ c.removed := fun hv ↦ v.property (he ▸ hv)
    simp only [he, ite_true]
    exact (e.val.property.resolve_left (fun hx ↦ ha hx.1)).2
  · have he' : e.val.val.val.2 = v.val := h.resolve_left he
    have ha : e.val.val.val.2 ∉ c.removed := fun hv ↦ v.property (he' ▸ hv)
    simp only [he, ite_false]
    exact (e.val.property.resolve_right (fun hx ↦ ha hx.2)).1

private def exposedOfNeighbor (c : Cut G) (v : c.Remaining) (w : c.cutNeighbors v.val) :
    c.ExposedAt v := by
  have hw := Finset.mem_inter.mp w.property
  let e := (incidentEdgeEquivNeighborFinset G v.val).symm ⟨w.val, hw.1⟩
  have hAdj := (G.mem_neighborFinset v.val w.val).mp hw.1
  have hB : c.IsBoundary e.val := by
    change c.IsBoundary (Edge.ofAdj hAdj)
    rcases Edge.ofAdj_endpoints hAdj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁.symm ▸ v.property, h₂.symm ▸ hw.2⟩
    · exact Or.inl ⟨h₁.symm ▸ hw.2, h₂.symm ▸ v.property⟩
  exact ⟨⟨e.val, hB⟩, c.exposedEndpoint_eq_of_incident v ⟨e.val, hB⟩ e.property⟩

/-- Exposed edges at a surviving site correspond to its neighbours in the deleted set. -/
def exposedNeighborEquiv (c : Cut G) (v : c.Remaining) :
    c.ExposedAt v ≃ c.cutNeighbors v.val where
  toFun e := ⟨(incidentEdgeEquivNeighborFinset G v.val (c.incidentOfExposed v e)).val,
    Finset.mem_inter.mpr ⟨(incidentEdgeEquivNeighborFinset G v.val _).property,
      c.exposed_neighbor_removed v e⟩⟩
  invFun := c.exposedOfNeighbor v
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change ((incidentEdgeEquivNeighborFinset G v.val).symm
      (incidentEdgeEquivNeighborFinset G v.val (c.incidentOfExposed v e))).val = e.val.val
    exact congrArg (fun i : IncidentEdge G v.val ↦ i.val)
      ((incidentEdgeEquivNeighborFinset G v.val).symm_apply_apply (c.incidentOfExposed v e))
  right_inv w := by
    apply Subtype.ext
    let w' : G.neighborFinset v.val := ⟨w.val, (Finset.mem_inter.mp w.property).1⟩
    change (incidentEdgeEquivNeighborFinset G v.val ((incidentEdgeEquivNeighborFinset G v.val).symm w')).val =
      w'.val
    exact congrArg (fun k : G.neighborFinset v.val ↦ k.val)
      ((incidentEdgeEquivNeighborFinset G v.val).apply_symm_apply w')

theorem card_exposedAt (c : Cut G) (v : c.Remaining) :
    Fintype.card (c.ExposedAt v) = (c.profile v.val).1 + (c.profile v.val).2 := by
  rw [c.profile_sum, Fintype.card_congr (c.exposedNeighborEquiv v), Fintype.card_coe]


abbrev ExposedSelected (c : Cut G) (v : c.Remaining) := {e : c.ExposedAt v // c.IsSelected e.val}
abbrev ExposedTraced (c : Cut G) (v : c.Remaining) := {e : c.ExposedAt v // ¬ c.IsSelected e.val}

instance (c : Cut G) (v : c.Remaining) : Fintype (c.ExposedSelected v) :=
  Subtype.fintype fun e : c.ExposedAt v ↦ c.IsSelected e.val
instance (c : Cut G) (v : c.Remaining) : Fintype (c.ExposedTraced v) :=
  Subtype.fintype fun e : c.ExposedAt v ↦ ¬ c.IsSelected e.val

private theorem exposedNeighbor_selected_iff (c : Cut G) (v : c.Remaining) (e : c.ExposedAt v) :
    c.IsSelected e.val ↔ (c.exposedNeighborEquiv v e).val ∈ c.selectedAt v.val := by
  rw [mem_selectedAt]
  have he := (c.incidentOfExposed v e).property
  change ((e.val.val.val.1, e.val.val.val.2) ∈ c.selected ∨
    (e.val.val.val.2, e.val.val.val.1) ∈ c.selected) ↔
      (v.val, (c.incidentOfExposed v e).other) ∈ c.selected
  unfold IncidentEdge.other
  by_cases hl : e.val.val.val.1 = v.val
  · have hnot : (e.val.val.val.2, e.val.val.val.1) ∉ c.selected := fun h ↦
      v.property (hl ▸ (c.valid _ h).2.2)
    simp only [hnot, or_false]
    change _ ↔ (v.val, if e.val.val.val.1 = v.val then e.val.val.val.2 else e.val.val.val.1) ∈ c.selected
    rw [ite_eq_left hl, hl]
  · have hr : e.val.val.val.2 = v.val := he.resolve_left hl
    have hnot : (e.val.val.val.1, e.val.val.val.2) ∉ c.selected := fun h ↦
      v.property (hr ▸ (c.valid _ h).2.2)
    simp only [hnot, false_or]
    change _ ↔ (v.val, if e.val.val.val.1 = v.val then e.val.val.val.2 else e.val.val.val.1) ∈ c.selected
    rw [ite_eq_right hl, hr]

def exposedSelectedEquiv (c : Cut G) (v : c.Remaining) :
    c.ExposedSelected v ≃ c.selectedAt v.val :=
  (Equiv.subtypeEquiv (c.exposedNeighborEquiv v) (c.exposedNeighbor_selected_iff v)).trans
    (Equiv.subtypeSubtypeEquivSubtype (fun {_} h ↦ c.selectedAt_subset_cutNeighbors v.val h))

def exposedTracedEquiv (c : Cut G) (v : c.Remaining) :
    c.ExposedTraced v ≃ (c.cutNeighbors v.val \ c.selectedAt v.val : Finset V) :=
  (Equiv.subtypeEquiv (c.exposedNeighborEquiv v) (fun e ↦ not_congr (c.exposedNeighbor_selected_iff v e))).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun w ↦ w ∈ c.cutNeighbors v.val)
      (fun w ↦ w ∉ c.selectedAt v.val)).trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_sdiff.symm))

theorem card_exposedSelected (c : Cut G) (v : c.Remaining) :
    Fintype.card (c.ExposedSelected v) = (c.profile v.val).1 :=
  (Fintype.card_congr (c.exposedSelectedEquiv v)).trans (Fintype.card_coe _)

theorem card_exposedTraced (c : Cut G) (v : c.Remaining) :
    Fintype.card (c.ExposedTraced v) = (c.profile v.val).2 :=
  (Fintype.card_congr (c.exposedTracedEquiv v)).trans (Fintype.card_coe _)

/-- The Haar endpoint of a selected surviving site at any nonzero bond dimension. -/
def cutHaarEndpointAt (c : Cut G) (D p : ℕ) [NeZero D] (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) : FrontierHaar.Endpoint D :=
  FrontierHaar.Endpoint.ofBasis D (p * D ^ (c.profile v.val.val).2) (c.profile v.val.val).1
    (c.selectedEndpoints_profile_pos _ v.property) (by
      have h₁ : 0 < D ^ (c.profile v.val.val).1 := pow_pos (NeZero.pos D) _
      have h₂ : 0 < D ^ (c.profile v.val.val).2 := pow_pos (NeZero.pos D) _
      have h₃ := Nat.le_mul_of_pos_right p h₂
      have h₄ := Nat.le_mul_of_pos_right (p * D ^ (c.profile v.val.val).2) h₁
      omega)

def cutHaarEndpoint (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (v : c.AugmentedSite c.selectedEndpoints) :
    FrontierHaar.Endpoint := c.cutHaarEndpointAt 5 p hp v

def selectedLabelOrder (c : Cut G) (v : c.Remaining) :
    Fin (c.profile v.val).1 ≃ c.ExposedSelected v :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, c.card_exposedSelected])

def selectedLabelNumberingAt (c : Cut G) (D : ℕ) (v : c.Remaining) :
    (c.ExposedSelected v → Fin D) ≃ Fin (D ^ (c.profile v.val).1) :=
  (Equiv.arrowCongr (c.selectedLabelOrder v).symm (Equiv.refl _)).trans
    ((Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])))

-- The numbering keeps the same order as the lifted Haar observable: bath first, selected labels second.
def endpointNumberingAt (c : Cut G) (D p : ℕ) [NeZero D] (hp : 2 ≤ p) (v : c.AugmentedSite c.selectedEndpoints) :
    c.EndpointRows v.val D p ≃ Fin (c.cutHaarEndpointAt D p hp v).Dim := by
  classical
  let ei := Equiv.piEquivPiSubtypeProd (fun e : c.ExposedAt v.val ↦ c.IsSelected e.val)
    (fun _ ↦ Fin D)
  let eOrder := (Equiv.prodCongr (Equiv.refl (Fin p)) ei).trans
    ((Equiv.prodCongr (Equiv.refl (Fin p)) (Equiv.prodComm
      (c.ExposedSelected v.val → Fin D) (c.ExposedTraced v.val → Fin D))).trans
      (Equiv.prodAssoc _ _ _).symm)
  let eBath : (Fin p × (c.ExposedTraced v.val → Fin D)) ≃
      Fin (p * D ^ (c.profile v.val.val).2) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, c.card_exposedTraced])
  exact (eOrder.trans (eBath.prodCongr (c.selectedLabelNumberingAt D v.val))).trans finProdFinEquiv


def selectedLabelNumbering (c : Cut G) (v : c.Remaining) :
    (c.ExposedSelected v → Fin 5) ≃ Fin (5 ^ (c.profile v.val).1) := c.selectedLabelNumberingAt 5 v

def endpointNumbering (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (v : c.AugmentedSite c.selectedEndpoints) :
    c.EndpointRows v.val 5 p ≃ Fin (c.cutHaarEndpoint p hp v).Dim := c.endpointNumberingAt 5 p hp v

def selectedSiteOrder (c : Cut G) :
    Fin (Fintype.card (c.AugmentedSite c.selectedEndpoints)) ≃ c.AugmentedSite c.selectedEndpoints :=
  (Fintype.equivFin _).symm

/-- Enumerate a finite endpoint family in the order of its index. -/
def haarListOfFn {D : ℕ} : {n : ℕ} → (Fin n → FrontierHaar.Endpoint D) → List (FrontierHaar.Endpoint D)
  | 0, _ => []
  | n + 1, es => es 0 :: haarListOfFn (fun j : Fin n ↦ es j.succ)

theorem haarListOfFn_eq {D n : ℕ} (es : Fin n → FrontierHaar.Endpoint D) :
    haarListOfFn es = List.ofFn es := by
  induction n with
  | zero => simp [haarListOfFn]
  | succ n ih => simp [haarListOfFn, List.ofFn_succ, ih]

/-- One Haar group for each endpoint with at least one selected leg. -/
def cutHaarListAt (c : Cut G) (D p : ℕ) [NeZero D] (hp : 2 ≤ p) : List (FrontierHaar.Endpoint D) :=
  haarListOfFn fun j ↦ c.cutHaarEndpointAt D p hp (c.selectedSiteOrder j)

def cutHaarList (c : Cut G) (p : ℕ) (hp : 2 ≤ p) : List FrontierHaar.Endpoint := c.cutHaarListAt 5 p hp

private def augmentedSelectedSiteEquiv (c : Cut G) :
    c.AugmentedSite c.selectedEndpoints ≃ c.selectedEndpoints where
  toFun v := ⟨v.val.val, v.property⟩
  invFun v := ⟨⟨v.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ v.property)⟩, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem siteWeight_one_outside (c : Cut G) (v : V) (h : v ∉ c.selectedEndpoints) :
    c.siteWeight v = 1 := by
  have hnone : c.selectedAt v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun w hw ↦ h ((c.mem_selectedEndpoints v).2 ⟨w, mem_selectedAt.mp hw⟩))
  simp [siteWeight, profile, hnone, weight]

/-- The product of actual endpoint Haar factors is bounded by the certified
frontier weight for the same cut. -/
theorem cutHaarList_factor_le (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (hdegree : ∀ v, G.degree v = 4) :
    FrontierHaar.boundaryFactor (c.cutHaarList p hp) ≤ (c.frontierWeight : ℝ) := by
  rw [FrontierHaar.boundaryFactor, cutHaarList, cutHaarListAt, haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  have hsum := (c.selectedSiteOrder.prod_comp
    (fun v ↦ (c.cutHaarEndpoint p hp v).factor))
  change (∏ j, (c.cutHaarEndpoint p hp (c.selectedSiteOrder j)).factor) ≤ _
  rw [hsum]
  refine (Finset.prod_le_prod₀
    (g := fun v : c.AugmentedSite c.selectedEndpoints ↦ (c.siteWeight v.val.val : ℝ))
    (fun v _ ↦ (c.cutHaarEndpoint p hp v).factor_nonneg)
    (fun v _ ↦ ?_)).trans ?_
  · exact FrontierHaar.Endpoint.factor_le_cut_weight _ p (c.profile v.val.val).2 hp rfl
      (c.rootType_mem v.val.val (hdegree v.val.val) (c.selectedEndpoints_profile_pos _ v.property))
  · have he := (c.augmentedSelectedSiteEquiv.prod_comp fun v ↦ (c.siteWeight v.val : ℝ))
    change (∏ v : c.AugmentedSite c.selectedEndpoints,
      (c.siteWeight (c.augmentedSelectedSiteEquiv v).val : ℝ)) ≤ _
    rw [he]
    have hh : (∏ v : c.selectedEndpoints, (c.siteWeight v.val : ℝ)) =
        ∏ v ∈ c.selectedEndpoints, (c.siteWeight v : ℝ) :=
      Finset.prod_coe_sort c.selectedEndpoints (fun v ↦ (c.siteWeight v : ℝ))
    rw [hh, frontierWeight, Rat.cast_prod]
    exact le_of_eq (Finset.prod_subset c.selectedEndpoints.subset_univ
      (fun v _ hv ↦ by rw [c.siteWeight_one_outside v hv]; norm_num))

/-- Fubini converts a pointwise Haar-coordinate representation and a
measure-preserving family of sample rotations into the initial Haar factor. -/
theorem initial_of_boundary_rotation_representation {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (es : List (FrontierHaar.Endpoint D)) (σ : Ω → FrontierHaar.BoundaryMatrix es)
    (f : Ω → ℝ) (rotate : FrontierHaar.BoundarySample es → Ω → Ω)
    (hσ : Measurable σ) (hf : Measurable f)
    (hPos : ∀ᵐ x ∂μ, (σ x).PosSemidef) (hTrace : ∀ᵐ x ∂μ, (σ x).trace = 1)
    (hpres : ∀ u, MeasurePreserving (rotate u) μ μ)
    (hrep : ∀ x u, FrontierHaar.boundaryEnergy es (σ x) u = f (rotate u x)) :
    (∫ x, f x ∂μ) ≤ FrontierHaar.boundaryFactor es := by
  obtain ⟨hint, hbound⟩ := FrontierHaar.integral_weighted_boundaryEnergy_le
    (μ := μ) es σ (fun _ ↦ 1) hσ measurable_const (fun _ ↦ zero_le_one)
    (integrable_const _) hPos hTrace
  simp only [one_mul] at hint hbound
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hbound
  have hfixed (u : FrontierHaar.BoundarySample es) :
      (∫ x, FrontierHaar.boundaryEnergy es (σ x) u ∂μ) = ∫ x, f x ∂μ := by
    simp_rw [hrep]
    have hmap := integral_map (μ := μ) (hpres u).measurable.aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [(hpres u).map_eq] at hmap
    exact hmap.symm
  rw [integral_prod_symm _ hint] at hbound
  simpa only [hfixed, integral_const, probReal_univ, smul_eq_mul, one_mul] using hbound


/-- The selected coordinate energy of a single activity profile. -/
def observedProfileEnergy {D : ℕ} (c : Cut G) (A : SiteRows G D p) (U : Finset V) : ℝ :=
  ∑ j : c.SelectedEdge → FrontierTracelessBasis.Direction D, ‖(c.selectedState A U * c.selectedProduct j).trace‖ ^ 2

theorem observedProfileEnergy_inactive {D : ℕ} (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (v : V) (hv : v ∈ c.selectedEndpoints) (hvU : v ∉ U)
    (hchild : ((c.fullDeletion v).cutGram A U).trace ≠ 0) :
    c.observedProfileEnergy A U = 0 := by
  simp only [observedProfileEnergy, c.selectedCoordinate_inactive_zero A U v
    ((c.mem_selectedEndpoints v).1 hv) hvU hchild, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero]

theorem integrable_observedProfileEnergy {D : ℕ} [NeZero D] (c : Cut G) (U : Finset V) (hp : 1 < p) :
    Integrable (fun x ↦ c.observedProfileEnergy (gaussianGraphRows x) U) (gaussianGraphLaw G D p) := by
  let ρ := fun x : gaussianGraphSamples G D p ↦ c.selectedState (gaussianGraphRows x) U
  let F := fun X : Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ ↦
    ∑ j, ‖(X * c.selectedProduct j).trace‖ ^ 2
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Matrix (c.SelectedEdge → Fin D)
      (c.SelectedEdge → Fin D) ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  refine (integrable_const C).mono' (hF.measurable.comp
    (c.measurable_gaussianSelectedState (D := D) (p := p) U)).aestronglyMeasurable ?_
  filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with x hx
  have hnorm := FrontierHaar.frobenius_sq_le_one_of_density (ρ x)
    (c.selectedState_posSemidef _ _) (c.selectedState_trace _ _ (hx c U))
  apply hC
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (ρ x)]

/-- The initial estimate for an arbitrary pair reduces to one bound for each
profile whose selected endpoints are all active. -/
theorem gaussianErrorMean_le_of_active_profiles {D : ℕ} [NeZero D] (c : Cut G)
    (U U' : Finset V) (hp : 1 < p) {C : ℝ} (hC : 0 ≤ C)
    (hActive : ∀ S : Finset V, c.selectedEndpoints ⊆ S →
      (∫ x, c.observedProfileEnergy (gaussianGraphRows x) S ∂gaussianGraphLaw G D p) ≤
        C) :
    c.gaussianErrorMean (D := D) (p := p) U U' ≤ 4 * C := by
  have hpBound (S : Finset V) :
      (∫ x, c.observedProfileEnergy (gaussianGraphRows x) S ∂gaussianGraphLaw G D p) ≤
        C := by
    by_cases hS : c.selectedEndpoints ⊆ S
    · exact hActive S hS
    · obtain ⟨v, hv, hvS⟩ := Finset.not_subset.mp hS
      have hz : ∀ᵐ x ∂gaussianGraphLaw G D p, c.observedProfileEnergy (gaussianGraphRows x) S = 0 := by
        filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with x hx
        exact c.observedProfileEnergy_inactive (gaussianGraphRows x) S v hv hvS (hx (c.fullDeletion v) S)
      rw [integral_congr_ae hz, integral_zero]
      exact hC
  have hpoint (A : SiteRows G D p) :
      c.observedErrorAt A U U' ≤ 2 * c.observedProfileEnergy A U + 2 * c.observedProfileEnergy A U' := by
    simp only [observedErrorAt, observedProfileEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.sub_mul, Matrix.trace_sub]
    have h := norm_sub_le ((c.selectedState A U' * c.selectedProduct j).trace)
      ((c.selectedState A U * c.selectedProduct j).trace)
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hsq := sq_nonneg (‖(c.selectedState A U' * c.selectedProduct j).trace‖ -
      ‖(c.selectedState A U * c.selectedProduct j).trace‖)
    nlinarith [hs, hsq]
  have hI := (c.integrable_observedProfileEnergy (D := D) U hp).const_mul (2 : ℝ)
  have hI' := (c.integrable_observedProfileEnergy (D := D) U' hp).const_mul (2 : ℝ)
  unfold gaussianErrorMean
  calc
    _ ≤ ∫ x, (2 * c.observedProfileEnergy (gaussianGraphRows x) U +
        2 * c.observedProfileEnergy (gaussianGraphRows x) U') ∂gaussianGraphLaw G D p :=
      integral_mono (c.integrable_gaussianErrorAt hp U U') (hI.add hI') (fun _ ↦ hpoint _)
    _ ≤ _ := by
      rw [integral_add hI hI', integral_const_mul, integral_const_mul]
      linarith [hpBound U, hpBound U']


theorem observedErrorMean_le_of_active_profiles (c : Cut G) (U U' : Finset V) (hp : 1 < p)
    (hActive : ∀ S : Finset V, c.selectedEndpoints ⊆ S →
      (∫ x, c.observedProfileEnergy (gaussianGraphRows x) S ∂gaussianGraphLaw G 5 p) ≤
        (c.frontierWeight : ℝ)) :
    c.observedErrorMean (p := p) U U' ≤ 4 * (c.frontierWeight : ℝ) :=
  c.gaussianErrorMean_le_of_active_profiles U U' hp (Rat.cast_nonneg.mpr c.frontierWeight_pos.le) hActive

end

end PEPSProofs.FrontierFive.Cut
