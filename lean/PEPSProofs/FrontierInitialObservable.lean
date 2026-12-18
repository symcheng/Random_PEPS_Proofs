import PEPSProofs.FrontierInitialIndex
import QICLean.Analysis.TraceDistance

/-! Algebra for lifting selected observables to the actual augmented cut. -/

open scoped Matrix Kronecker BigOperators

namespace PEPSProofs.FrontierFive.Cut

open FrontierTracelessBasis FrontierHaar

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ} [NeZero D]

/-- Lift a selected observable by the identity on separately traced cut legs. -/
def liftSelectedObservable (c : Cut G) (j : c.SelectedEdge → Direction D) :
    Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ := by
  classical
  exact ((c.selectedProduct j) ⊗ₖ (1 : Matrix (c.TracedEdge → Fin D) (c.TracedEdge → Fin D) ℂ)).submatrix
    c.splitBoundary c.splitBoundary

/-- Lift the same observable to also act as the identity on the augmented physical registers. -/
def liftAugmentedObservable (c : Cut G) (S : Finset V) (j : c.SelectedEdge → Direction D) :
    Matrix ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p)
      ((c.BoundaryEdge → Fin D) × c.AugmentedRows S p) ℂ := by
  classical
  exact c.liftSelectedObservable j ⊗ₖ
    (1 : Matrix (c.AugmentedRows S p) (c.AugmentedRows S p) ℂ)

omit [NeZero D] in
theorem selectedCoordinate_eq_augmentedPairing (c : Cut G) (A : SiteRows G D p)
    (U S : Finset V) (hS : S ⊆ U) (j : c.SelectedEdge → Direction D) :
    (c.selectedState A U * c.selectedProduct j).trace =
      (c.augmentedState A U S * c.liftAugmentedObservable S j).trace := by
  classical
  let e := c.splitBoundary (D := D)
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  rw [selectedState, Matrix.trace_partialTraceRight_mul]
  let X := (c.cutState A U).submatrix e.symm e.symm *
    ((c.selectedProduct j) ⊗ₖ (1 : Matrix (c.TracedEdge → Fin D) (c.TracedEdge → Fin D) ℂ))
  change X.trace = _
  have ht := Matrix.trace_submatrix_equiv e X
  rw [← ht]
  unfold X
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_submatrix]
  have hLeft : (c.cutState A U).submatrix (e.symm ∘ e) (e.symm ∘ e) = c.cutState A U := by
    ext a b
    simp
  rw [hLeft]
  change (c.cutState A U * c.liftSelectedObservable j).trace = _
  rw [← c.partialTrace_augmentedState A U S hS, Matrix.trace_partialTraceRight_mul]
  rfl

omit [NeZero D] in
/-- The selected product has the same entrywise factors grouped by their surviving endpoints. -/
theorem selectedProduct_eq_fiber_product (c : Cut G) (j : c.SelectedEdge → Direction D)
    (a b : c.SelectedEdge → Fin D) :
    c.selectedProduct j a b = ∏ v : c.AugmentedSite c.selectedEndpoints,
      ∏ e : c.ExposedSelected v.val,
        observable (j (c.selectedFiberEquiv.symm ⟨v, e⟩))
          (a (c.selectedFiberEquiv.symm ⟨v, e⟩)) (b (c.selectedFiberEquiv.symm ⟨v, e⟩)) := by
  change (∏ e, observable (j e) (a e) (b e)) = _
  rw [← c.selectedFiberEquiv.symm.prod_comp, Fintype.prod_sigma]

/-- Local selected labels are the corresponding global product labels. -/
def localProductLabel (c : Cut G) (v : c.AugmentedSite c.selectedEndpoints)
    (j : c.SelectedEdge → Direction D) : c.ExposedSelected v.val → Direction D :=
  fun e ↦ j (c.selectedFiberEquiv.symm ⟨v, e⟩)

private theorem selectedCoordinateNumbering_eq (c : Cut G)
    (v : c.AugmentedSite c.selectedEndpoints) (j : c.SelectedEdge → Direction D) :
    directionsEquiv D _ (c.selectedCoordinateNumberingAt (D := D) j v) =
      c.localProductLabel v j ∘ c.selectedLabelOrder v.val := by
  funext k
  change directionsEquiv D _ ((directionsEquiv D _).symm
    (c.localProductLabel v j ∘ c.selectedLabelOrder v.val)) k = _
  rw [Equiv.apply_symm_apply]

private theorem numberedObservable_eq_indexed (c : Cut G) (v : c.AugmentedSite c.selectedEndpoints)
    (j : c.SelectedEdge → Direction D) (a b : c.ExposedSelected v.val → Fin D) :
    numberedObservable (directionsEquiv D _ (c.selectedCoordinateNumberingAt (D := D) j v))
        (c.selectedLabelNumberingAt D v.val a) (c.selectedLabelNumberingAt D v.val b) =
      indexedObservable (c.localProductLabel v j) a b := by
  rw [c.selectedCoordinateNumbering_eq]
  let e : Fin (D ^ (c.profile v.val.val).1) ≃ (Fin (c.profile v.val.val).1 → Fin D) :=
    (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).trans
      (Fintype.equivFin _).symm
  let hcard : Fintype.card (Fin (c.profile v.val.val).1 → Fin D) = D ^ (c.profile v.val.val).1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hNum (q : c.ExposedSelected v.val → Fin D) :
      e (c.selectedLabelNumberingAt D v.val q) = q ∘ c.selectedLabelOrder v.val := by
    change (Fintype.equivFin _).symm
      ((finCongr hcard.symm) ((finCongr hcard) ((Fintype.equivFin _) (q ∘ c.selectedLabelOrder v.val)))) =
        q ∘ c.selectedLabelOrder v.val
    have hCast (i : Fin (Fintype.card (Fin (c.profile v.val.val).1 → Fin D))) :
        (finCongr hcard.symm) ((finCongr hcard) i) = i := Fin.ext rfl
    rw [hCast, Equiv.symm_apply_apply]
  change productObservable (c.localProductLabel v j ∘ c.selectedLabelOrder v.val)
    (e (c.selectedLabelNumberingAt D v.val a)) (e (c.selectedLabelNumberingAt D v.val b)) = _
  rw [hNum a, hNum b]
  change (∏ k, observable (c.localProductLabel v j (c.selectedLabelOrder v.val k))
    (a (c.selectedLabelOrder v.val k)) (b (c.selectedLabelOrder v.val k))) = _
  exact (c.selectedLabelOrder v.val).prod_comp
    (fun k ↦ observable (c.localProductLabel v j k) (a k) (b k))

private def bathNumber (c : Cut G) (p : ℕ) (v : c.Remaining) :
    (Fin p × (c.ExposedTraced v → Fin D)) ≃ Fin (p * D ^ (c.profile v.val).2) := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, c.card_exposedTraced]

private theorem endpointNumber_pair (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) (x : c.EndpointRows v.val D p) :
    finProdFinEquiv.symm (c.endpointNumberingAt D p hp v x) =
      (c.bathNumber p v.val (x.1, fun e ↦ x.2 e.val),
        c.selectedLabelNumberingAt D v.val (fun e ↦ x.2 e.val)) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In native coordinates the lifted observable ignores the traced labels
except for the equality condition imposed by its bath identity. -/
theorem nativeLiftedObservable_apply (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) (j : c.SelectedEdge → Direction D)
    (a b : c.EndpointRows v.val D p) :
    c.nativeLiftedObservableAt (D := D) p hp v j a b =
      (if (a.1, (fun e : c.ExposedTraced v.val ↦ a.2 e.val)) =
          (b.1, (fun e : c.ExposedTraced v.val ↦ b.2 e.val)) then 1 else 0) *
        indexedObservable (c.localProductLabel v j) (fun e ↦ a.2 e.val) (fun e ↦ b.2 e.val) := by
  classical
  change bathLift (p * D ^ (c.profile v.val.val).2)
    (numberedObservable (directionsEquiv D _ (c.selectedCoordinateNumberingAt (D := D) j v)))
    (c.endpointNumberingAt D p hp v a) (c.endpointNumberingAt D p hp v b) = _
  let O := numberedObservable (directionsEquiv D _ (c.selectedCoordinateNumberingAt (D := D) j v))
  let Q := (1 : Matrix (Fin (p * D ^ (c.profile v.val.val).2))
    (Fin (p * D ^ (c.profile v.val.val).2)) ℂ) ⊗ₖ O
  let Number (r : c.EndpointRows v.val D p) :
      Fin (p * D ^ (c.profile v.val.val).2) × Fin (D ^ (c.profile v.val.val).1) :=
    finProdFinEquiv.symm (c.endpointNumberingAt D p hp v r)
  let Pair (r : c.EndpointRows v.val D p) :=
    (c.bathNumber p v.val (r.1, fun e ↦ r.2 e.val), c.selectedLabelNumberingAt D v.val (fun e ↦ r.2 e.val))
  have hNum (r : c.EndpointRows v.val D p) : Number r = Pair r := c.endpointNumber_pair p hp v r
  change Q (Number a) (Number b) = _
  refine (congrArg₂ Q (hNum a) (hNum b)).trans ?_
  change (if (Pair a).1 = (Pair b).1 then 1 else 0) *
    numberedObservable (directionsEquiv D _ (c.selectedCoordinateNumberingAt (D := D) j v))
      (c.selectedLabelNumberingAt D v.val (fun e ↦ a.2 e.val))
      (c.selectedLabelNumberingAt D v.val (fun e ↦ b.2 e.val)) = _
  rw [c.numberedObservable_eq_indexed]
  by_cases hb : (a.1, (fun e : c.ExposedTraced v.val ↦ a.2 e.val)) =
      (b.1, (fun e : c.ExposedTraced v.val ↦ b.2 e.val))
  · have he : (Pair a).1 = (Pair b).1 := congrArg (c.bathNumber p v.val) hb
    rw [ite_eq_left he, ite_eq_left hb]
  · have he : (Pair a).1 ≠ (Pair b).1 := fun h ↦ hb ((c.bathNumber p v.val).injective h)
    rw [ite_eq_right he, ite_eq_right hb]


private abbrev SelectedGroups (c : Cut G) (p : ℕ) (D : ℕ) := c.GroupedLabels c.selectedEndpoints D p

private def recouple (c : Cut G) (p : ℕ) (a : SelectedGroups c p D) :=
  (c.augmentedRegisterEquiv c.selectedEndpoints).symm a

omit [Fintype V] [DecidableRel G.Adj] [NeZero D] in
private theorem recouple_inner (c : Cut G) (p : ℕ) (a : SelectedGroups c p D)
    (v : c.AugmentedSite c.selectedEndpoints) (e : c.ExposedAt v.val) :
    (c.recouple p a).1 e.val = (a.1 v).2 e := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨e, he⟩ := e
  change c.exposedEndpoint e = v at he
  subst v
  change (if h : (c.exposedEndpoint e).val ∈ c.selectedEndpoints then _ else _) = _
  rw [dite_eq_left hv]

omit [Fintype V] [DecidableRel G.Adj] [NeZero D] in
private theorem recouple_outer (c : Cut G) (p : ℕ) (a : SelectedGroups c p D)
    (v : c.UnaugmentedSite c.selectedEndpoints) (e : c.ExposedAt v.val) :
    (c.recouple p a).1 e.val = a.2 v e := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨e, he⟩ := e
  change c.exposedEndpoint e = v at he
  subst v
  change (if h : (c.exposedEndpoint e).val ∈ c.selectedEndpoints then _ else _) = _
  rw [dite_eq_right hv]

private def bathAt (c : Cut G) (v : c.AugmentedSite c.selectedEndpoints)
    (row : c.EndpointRows v.val D p) : Fin p × (c.ExposedTraced v.val → Fin D) :=
  (row.1, fun e ↦ row.2 e.val)

omit [Fintype V] [DecidableRel G.Adj] in
omit [NeZero D] in
private theorem equality_traced_and_physical_iff (c : Cut G) (p : ℕ) (a b : SelectedGroups c p D) :
    ((c.splitBoundary (c.recouple p a).1).2 = (c.splitBoundary (c.recouple p b).1).2 ∧
      (c.recouple p a).2 = (c.recouple p b).2) ↔
    ((∀ v, c.bathAt v (a.1 v) = c.bathAt v (b.1 v)) ∧ a.2 = b.2) := by
  change ((fun e : c.TracedEdge ↦ (c.recouple p a).1 e.val) =
      (fun e : c.TracedEdge ↦ (c.recouple p b).1 e.val) ∧
      (fun v ↦ (a.1 v).1) = (fun v ↦ (b.1 v).1)) ↔ _
  constructor
  · rintro ⟨hE, hP⟩
    constructor
    · intro v
      apply Prod.ext
      · exact congrFun hP v
      · funext e
        have h := congrFun hE (⟨e.val.val, e.property⟩ : c.TracedEdge)
        rw [c.recouple_inner p a v e.val, c.recouple_inner p b v e.val] at h
        exact h
    · funext v e
      have he : ¬ c.IsSelected e.val := by
        intro hs
        have h := c.exposedEndpoint_mem_selectedEndpoints ⟨e.val, hs⟩
        exact v.property (e.property ▸ h)
      have h := congrFun hE (⟨e.val, he⟩ : c.TracedEdge)
      rw [c.recouple_outer p a v e, c.recouple_outer p b v e] at h
      exact h
  · rintro ⟨hB, hO⟩
    constructor
    · funext e
      by_cases h : (c.exposedEndpoint e.val).val ∈ c.selectedEndpoints
      · let v : c.AugmentedSite c.selectedEndpoints := ⟨c.exposedEndpoint e.val, h⟩
        let k : c.ExposedAt v.val := ⟨e.val, rfl⟩
        have hv := congrFun (congrArg Prod.snd (hB v)) (⟨k, e.property⟩ : c.ExposedTraced v.val)
        rw [c.recouple_inner p a v k, c.recouple_inner p b v k]
        exact hv
      · let v : c.UnaugmentedSite c.selectedEndpoints := ⟨c.exposedEndpoint e.val, h⟩
        let k : c.ExposedAt v.val := ⟨e.val, rfl⟩
        rw [c.recouple_outer p a v k, c.recouple_outer p b v k]
        exact congrFun (congrFun hO v) k
    · funext v
      exact congrArg (fun z : Fin p × (c.ExposedTraced v.val → Fin D) ↦ z.1) (hB v)

omit [NeZero D] in
private theorem recoupled_product (c : Cut G) (p : ℕ) (a b : SelectedGroups c p D)
    (j : c.SelectedEdge → Direction D) :
    c.selectedProduct j (c.splitBoundary (c.recouple p a).1).1 (c.splitBoundary (c.recouple p b).1).1 =
      ∏ v, indexedObservable (c.localProductLabel v j) (fun e ↦ (a.1 v).2 e.val)
        (fun e ↦ (b.1 v).2 e.val) := by
  rw [selectedProduct_eq_fiber_product]
  refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  change observable (c.localProductLabel v j e)
    ((c.recouple p a).1 e.val.val) ((c.recouple p b).1 e.val.val) = _
  rw [c.recouple_inner p a v e.val, c.recouple_inner p b v e.val]

omit [NeZero D] in
private theorem liftSelectedObservable_apply (c : Cut G) (j : c.SelectedEdge → Direction D)
    (a b : c.BoundaryEdge → Fin D) :
    c.liftSelectedObservable j a b =
      c.selectedProduct j (c.splitBoundary a).1 (c.splitBoundary b).1 *
        (if (c.splitBoundary a).2 = (c.splitBoundary b).2 then 1 else 0) := by
  classical
  simp [liftSelectedObservable, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [NeZero D] in
private theorem liftAugmentedObservable_apply (c : Cut G) (S : Finset V) (j : c.SelectedEdge → Direction D)
    (a b : (c.BoundaryEdge → Fin D) × c.AugmentedRows S p) :
    c.liftAugmentedObservable S j a b =
      (c.selectedProduct j (c.splitBoundary a.1).1 (c.splitBoundary b.1).1 *
        (if (c.splitBoundary a.1).2 = (c.splitBoundary b.1).2 then 1 else 0)) *
        (if a.2 = b.2 then 1 else 0) := by
  classical
  obtain ⟨a, r⟩ := a
  obtain ⟨b, s⟩ := b
  simp [liftAugmentedObservable, Matrix.kroneckerMap_apply, Matrix.one_apply, liftSelectedObservable_apply]

set_option maxHeartbeats 650000 in
/-- The physically lifted graph observable is the Haar product observable on
the augmented endpoint registers and the identity on the exterior. -/
theorem liftedObservable_eq_family (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (j : c.SelectedEdge → Direction D) :
    (c.liftAugmentedObservable (p := p) c.selectedEndpoints j).submatrix (c.recouple p) (c.recouple p) =
      c.familyMatrix c.selectedEndpoints (fun v ↦ c.nativeLiftedObservableAt (D := D) p hp v j) ⊗ₖ
        (1 : Matrix (c.ExteriorLabels c.selectedEndpoints D) (c.ExteriorLabels c.selectedEndpoints D) ℂ) := by
  classical
  ext a b
  change c.liftAugmentedObservable c.selectedEndpoints j (c.recouple p a) (c.recouple p b) =
    (∏ v, c.nativeLiftedObservableAt (D := D) p hp v j (a.1 v) (b.1 v)) * (if a.2 = b.2 then 1 else 0)
  rw [c.liftAugmentedObservable_apply]
  let Q (v : c.AugmentedSite c.selectedEndpoints) :=
    indexedObservable (c.localProductLabel v j) (fun e ↦ (a.1 v).2 e.val) (fun e ↦ (b.1 v).2 e.val)
  have hprod : (∏ v, c.nativeLiftedObservableAt (D := D) p hp v j (a.1 v) (b.1 v)) =
      ∏ v, (if c.bathAt v (a.1 v) = c.bathAt v (b.1 v) then 1 else 0) * Q v := by
    exact Finset.prod_congr rfl (fun v _ ↦ c.nativeLiftedObservable_apply p hp v j (a.1 v) (b.1 v))
  rw [hprod, c.recoupled_product p a b j]
  let hGlobal := (c.splitBoundary (c.recouple p a).1).2 = (c.splitBoundary (c.recouple p b).1).2
  let hPhysical := (c.recouple p a).2 = (c.recouple p b).2
  have he : hGlobal ∧ hPhysical ↔ _ := c.equality_traced_and_physical_iff p a b
  by_cases ha : (∀ v, c.bathAt v (a.1 v) = c.bathAt v (b.1 v)) ∧ a.2 = b.2
  · obtain ⟨hB, hO⟩ := ha
    obtain ⟨hE, hP⟩ := he.mpr ⟨hB, hO⟩
    simp [hGlobal, hPhysical] at hE hP
    simp [hE, hP, hO, hB, Q]
  · by_cases hO : a.2 = b.2
    · have hB : ∃ v, c.bathAt v (a.1 v) ≠ c.bathAt v (b.1 v) := by
        by_contra! hB
        exact ha ⟨hB, hO⟩
      obtain ⟨v, hv⟩ := hB
      have hz : (∏ w, (if c.bathAt w (a.1 w) = c.bathAt w (b.1 w) then 1 else 0) * Q w) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
      rw [hz, zero_mul]
      have hfail := mt he.mp ha
      by_cases hE : hGlobal
      · have hP : ¬ hPhysical := fun hP ↦ hfail ⟨hE, hP⟩
        simp [hPhysical] at hP
        simp [hP]
      · simp [hGlobal] at hE
        simp [hE]
    · rw [ite_eq_right hO, mul_zero]
      have hfail := mt he.mp ha
      by_cases hE : hGlobal
      · have hP : ¬ hPhysical := fun hP ↦ hfail ⟨hE, hP⟩
        simp [hPhysical] at hP
        simp [hP]
      · simp [hGlobal] at hE
        simp [hE]


set_option maxHeartbeats 650000 in
/-- The joint Haar boundary coordinate at the identity sample is the actual
selected graph coordinate. -/
theorem cutBoundaryCoordinate_eq_observed (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (A : SiteRows G D p) (U : Finset V) (hS : c.selectedEndpoints ⊆ U)
    (j : c.SelectedEdge → Direction D) :
    (c.cutBoundaryDensityAt (D := D) p hp A U *
      boundaryRotatedObservable (c.cutHaarListAt D p hp) (boundaryIdentity (c.cutHaarListAt D p hp))
        (c.cutBoundaryDirectionAt (D := D) p hp j)).trace =
      (c.selectedState A U * c.selectedProduct j).trace := by
  classical
  rw [c.selectedCoordinate_eq_augmentedPairing A U c.selectedEndpoints hS j]
  let e := (c.augmentedRegisterEquiv (D := D) (p := p) c.selectedEndpoints).symm
  have h := Matrix.trace_submatrix_equiv e
    (c.augmentedState A U c.selectedEndpoints * c.liftAugmentedObservable (p := p) c.selectedEndpoints j)
  rw [← Matrix.submatrix_mul_equiv _ _ e e e] at h
  change (c.groupedDensity A U c.selectedEndpoints *
    (c.liftAugmentedObservable (p := p) c.selectedEndpoints j).submatrix (c.recouple p) (c.recouple p)).trace =
    _ at h
  rw [c.liftedObservable_eq_family p hp j, ← Matrix.trace_partialTraceRight_mul] at h
  rw [c.boundaryObservable_eq_nativeAt (D := D) p hp j]
  unfold cutBoundaryDensityAt
  rw [Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv (c.cutBoundaryIndexAt (D := D) p hp).symm]
  exact h

/-- The unrotated Haar boundary energy equals the actual graph-coordinate energy. -/
theorem cutBoundaryEnergy_eq_observedProfileAt (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (A : SiteRows G D p) (U : Finset V) (hS : c.selectedEndpoints ⊆ U) :
    boundaryEnergy (c.cutHaarListAt D p hp) (c.cutBoundaryDensityAt (D := D) p hp A U)
      (boundaryIdentity (c.cutHaarListAt D p hp)) = c.observedProfileEnergy A U := by
  rw [boundaryEnergy_eq_sum_trace, ← (c.cutBoundaryDirectionAt (D := D) p hp).sum_comp, observedProfileEnergy]
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [c.cutBoundaryCoordinate_eq_observed p hp A U hS j])

theorem cutBoundaryEnergy_eq_observedProfile (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (A : SiteRows G 5 p) (U : Finset V) (hS : c.selectedEndpoints ⊆ U) :
    boundaryEnergy (c.cutHaarList p hp) (c.cutBoundaryDensity p hp A U)
      (boundaryIdentity (c.cutHaarList p hp)) = c.observedProfileEnergy A U :=
  c.cutBoundaryEnergy_eq_observedProfileAt (D := 5) p hp A U hS

/-- An arbitrary pair of actual Gaussian cut states obeys the initial Haar bound. -/
theorem gaussianErrorMean_initial (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U U' : Finset V) :
    c.gaussianErrorMean (D := D) (p := p) U U' ≤ 4 * boundaryFactor (c.cutHaarListAt D p hp) := by
  apply c.gaussianErrorMean_le_of_active_profiles U U' hp
    (boundaryFactor_nonneg (c.cutHaarListAt D p hp))
  intro S hS
  exact c.observedProfileEnergy_le_boundaryFactor p hp S hS
    (fun A ↦ c.cutBoundaryEnergy_eq_observedProfileAt (D := D) p hp A S hS)

/-- The initial Haar estimate for the actual Gaussian graph cut. -/
theorem observedErrorMean_initial (c : Cut G) (p : ℕ) (hp : 1 < p) (hdegree : ∀ v, G.degree v = 4)
    (U U' : Finset V) : c.observedErrorMean (p := p) U U' ≤ 4 * (c.frontierWeight : ℝ) := by
  have hp' : 2 ≤ p := hp
  apply c.observedErrorMean_le_of_active_profiles U U' hp
  intro S hS
  exact c.observedProfileEnergy_le_of_boundary_identity p hp' hdegree S hS
    (fun A ↦ c.cutBoundaryEnergy_eq_observedProfile p hp' A S hS)


end

end PEPSProofs.FrontierFive.Cut
