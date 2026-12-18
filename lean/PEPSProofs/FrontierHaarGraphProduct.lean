import PEPSProofs.FrontierEndpointRotationLaw
import PEPSProofs.FrontierHaarBoundary

/-! Independent row rotations of a finite family of actual graph endpoints. -/

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate Kronecker

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev FamilyRows (c : Cut G) (S : Finset V) (D p : ℕ) :=
  (v : c.AugmentedSite S) → c.EndpointRows v.val D p

instance (c : Cut G) (S : Finset V) : Fintype (c.FamilyRows S D p) := by
  classical
  exact Pi.instFintype

private instance (c : Cut G) (v : c.Remaining) : DecidableEq (c.EndpointRows v D p) :=
  Classical.decEq _

abbrev EndpointUnitaries (c : Cut G) (S : Finset V) (D p : ℕ) :=
  (v : c.AugmentedSite S) → Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ

/-- Sitewise transformations for a fixed family of endpoint unitaries. -/
def rotateFamilySite (c : Cut G) (S : Finset V) (hS : ∀ v ∈ S, v ∉ c.removed)
    (W : c.EndpointUnitaries S D p) (v : V) :
    gaussianGraphSiteSample G D p v → gaussianGraphSiteSample G D p v :=
  if h : v ∈ S then c.nativeEndpointRotation ⟨v, hS v h⟩ (W ⟨⟨v, hS v h⟩, h⟩)
  else id

/-- Rotate the independent actual graph samples at every chosen endpoint. -/
def rotateGraphFamily (c : Cut G) (S : Finset V) (hS : ∀ v ∈ S, v ∉ c.removed)
    (W : c.EndpointUnitaries S D p) (z : gaussianGraphSamples G D p) : gaussianGraphSamples G D p :=
  fun v ↦ c.rotateFamilySite S hS W v (z v)

/-- Every fixed product of endpoint rotations preserves the original Gaussian graph law. -/
theorem rotateGraphFamily_measurePreserving (c : Cut G) (S : Finset V)
    (hS : ∀ v ∈ S, v ∉ c.removed) (W : c.EndpointUnitaries S D p) :
    MeasurePreserving (c.rotateGraphFamily S hS W) (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) := by
  refine measurePreserving_pi _ _ fun v ↦ ?_
  by_cases hv : v ∈ S
  · simpa only [rotateFamilySite, dite_eq_left hv] using
      c.nativeEndpointRotation_measurePreserving ⟨v, hS v hv⟩ (W ⟨⟨v, hS v hv⟩, hv⟩)
  · simpa only [rotateFamilySite, dite_eq_right hv] using
      MeasurePreserving.id (gaussianGraphSiteLaw G D p v)

instance (c : Cut G) (S : Finset V) : Fintype (c.GroupedLabels S D p) := by
  classical
  exact instFintypeProd _ _

instance (c : Cut G) (S : Finset V) : DecidableEq (c.GroupedLabels S D p) :=
  Classical.decEq _

/-- The normalized augmented state in the common product coordinates of all endpoints. -/
def groupedDensity (c : Cut G) (A : SiteRows G D p) (U S : Finset V) :
    Matrix (c.GroupedLabels S D p) (c.GroupedLabels S D p) ℂ :=
  (c.augmentedState A U S).submatrix (c.augmentedRegisterEquiv S).symm
    (c.augmentedRegisterEquiv S).symm

/-- A one-endpoint unitary in the common product coordinates. -/
def groupedEndpointAction (c : Cut G) (S : Finset V) (v : c.AugmentedSite S)
    (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ) :
    Matrix (c.GroupedLabels S D p) (c.GroupedLabels S D p) ℂ :=
  (c.endpointAction S v (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)).submatrix
    (c.splitGrouped S v) (c.splitGrouped S v)

theorem groupedDensity_eq_endpointNormalized (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (hS : S ⊆ U) (v : c.AugmentedSite S) :
    c.groupedDensity A U S =
      (c.endpointNormalized A U S v).submatrix (c.splitGrouped S v) (c.splitGrouped S v) := by
  have h := c.endpointNormalized_eq_augmentedState A U S v hS
  dsimp only at h
  rw [h, Matrix.submatrix_submatrix]
  dsimp only [groupedDensity]
  congr 1 <;> funext i <;> simp

theorem groupedDensity_rotateGraph (c : Cut G) (U S : Finset V) (hS : S ⊆ U)
    (v : c.AugmentedSite S) (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ)
    (z : gaussianGraphSamples G D p) :
    let L := c.groupedEndpointAction S v W
    c.groupedDensity (gaussianGraphRows (c.rotateGraphEndpoint v.val W z)) U S =
      L * c.groupedDensity (gaussianGraphRows z) U S * Lᴴ := by
  dsimp only [groupedEndpointAction]
  rw [c.groupedDensity_eq_endpointNormalized _ U S hS v,
    c.groupedDensity_eq_endpointNormalized (gaussianGraphRows z) U S hS v,
    c.endpointNormalized_rotateGraph U S v (hS v.property) W z]
  let e := c.splitGrouped (D := D) (p := p) S v
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  have hsub (W : Matrix (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p)
      (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p) ℂ) :
      Wᴴ.submatrix (c.splitGrouped S v) (c.splitGrouped S v) =
        (W.submatrix (c.splitGrouped S v) (c.splitGrouped S v))ᴴ := rfl
  rw [hsub]

abbrev EndpointOperations (c : Cut G) (S : Finset V) (D p : ℕ) :=
  List ((v : c.AugmentedSite S) × Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ)

/-- Compose a finite ordered family of actual row rotations. -/
def rotateGraphSeries (c : Cut G) (S : Finset V) :
    c.EndpointOperations S D p → gaussianGraphSamples G D p → gaussianGraphSamples G D p
  | [] => id
  | a :: as => c.rotateGraphEndpoint a.1.val a.2 ∘ c.rotateGraphSeries S as

/-- The matrix of a finite ordered family of endpoint rotations. -/
def groupedActionSeries (c : Cut G) (S : Finset V) :
    c.EndpointOperations S D p →
      Matrix (c.GroupedLabels S D p) (c.GroupedLabels S D p) ℂ
  | [] => 1
  | a :: as => c.groupedEndpointAction S a.1 a.2 * c.groupedActionSeries S as

theorem rotateGraphSeries_measurePreserving (c : Cut G) (S : Finset V) (as : c.EndpointOperations S D p) :
    MeasurePreserving (c.rotateGraphSeries S as) (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) := by
  induction as with
  | nil => exact MeasurePreserving.id _
  | cons a as ih => exact (c.rotateGraphEndpoint_measurePreserving a.1.val a.2).comp ih

theorem groupedDensity_rotateSeries (c : Cut G) (U S : Finset V) (hS : S ⊆ U)
    (as : c.EndpointOperations S D p) (z : gaussianGraphSamples G D p) :
    let L := c.groupedActionSeries S as
    c.groupedDensity (gaussianGraphRows (c.rotateGraphSeries S as z)) U S =
      L * c.groupedDensity (gaussianGraphRows z) U S * Lᴴ := by
  induction as with
  | nil =>
      simp only [groupedActionSeries, rotateGraphSeries, id_eq, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
  | cons a as ih =>
      simp only
      rw [rotateGraphSeries, Function.comp_apply,
        c.groupedDensity_rotateGraph U S hS a.1 a.2 (c.rotateGraphSeries S as z), ih]
      simp only [groupedActionSeries, Matrix.conjTranspose_mul, Matrix.mul_assoc]


abbrev ExteriorLabels (c : Cut G) (S : Finset V) (D : ℕ) :=
  (v : c.UnaugmentedSite S) → c.ExposedAt v.val → Fin D

/-- A product operator assembled in the dependent endpoint register. -/
def familyMatrix (c : Cut G) (S : Finset V)
    (L : (v : c.AugmentedSite S) →
      Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) :
    Matrix (c.FamilyRows S D p) (c.FamilyRows S D p) ℂ :=
  Matrix.of fun a b ↦ ∏ v, L v (a v) (b v)

theorem familyMatrix_mul (c : Cut G) (S : Finset V)
    (L M : (v : c.AugmentedSite S) →
      Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) :
    c.familyMatrix S L * c.familyMatrix S M = c.familyMatrix S (fun v ↦ L v * M v) := by
  classical
  ext a b
  simp only [familyMatrix, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableRel G.Adj] in
theorem familyMatrix_conjTranspose (c : Cut G) (S : Finset V)
    (L : (v : c.AugmentedSite S) →
      Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ) :
    (c.familyMatrix S L)ᴴ = c.familyMatrix S (fun v ↦ (L v)ᴴ) := by
  ext a b
  simp only [familyMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

omit [DecidableRel G.Adj] in
theorem familyMatrix_one (c : Cut G) (S : Finset V) :
    c.familyMatrix (D := D) (p := p) S (fun _ ↦ 1) = 1 := by
  classical
  ext a b
  by_cases hab : a = b
  · subst b
    simp [familyMatrix, Matrix.one_apply]
  · have hne : ∃ v, a v ≠ b v := by
      by_contra! h
      exact hab (funext h)
    obtain ⟨v, hv⟩ := hne
    rw [familyMatrix, Matrix.of_apply, Finset.prod_eq_zero (Finset.mem_univ v),
      Matrix.one_apply, ite_eq_right hab]
    simp [hv]

private theorem updateProduct {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, DecidableEq (X j)] [DecidableEq J] (v : J) (W : Matrix (X v) (X v) ℂ)
    (a b : (w : J) → X w) [Decidable ((fun w : {w : J // w ≠ v} ↦ a w.val) =
      (fun w : {w : J // w ≠ v} ↦ b w.val))] :
    (∏ w, (Function.update (fun w ↦ (1 : Matrix (X w) (X w) ℂ)) v W w) (a w) (b w)) =
      W (a v) (b v) * (if (fun w : {w : J // w ≠ v} ↦ a w.val) =
        (fun w : {w : J // w ≠ v} ↦ b w.val) then 1 else 0) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  split
  · rename_i h
    refine Finset.prod_eq_one fun w hw ↦ ?_
    have hne := Finset.ne_of_mem_erase hw
    simp [Function.update_of_ne hne, congrFun h ⟨w, hne⟩]
  · rename_i h
    have hne : ∃ w : {w : J // w ≠ v}, a w.val ≠ b w.val := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨w, hw⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨w.property, Finset.mem_univ w.val⟩) ?_
    simp [Function.update_of_ne w.property, hw]

set_option maxHeartbeats 650000 in
/-- In the common coordinates, a one-site action is a product matrix with
identity on every other endpoint and every exterior register. -/
theorem groupedEndpointAction_eq_family (c : Cut G) (S : Finset V) (v : c.AugmentedSite S)
    (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ) :
    c.groupedEndpointAction S v W =
      c.familyMatrix S (Function.update (fun _ ↦ 1) v (W : Matrix (c.EndpointRows v.val D p)
        (c.EndpointRows v.val D p) ℂ)) ⊗ₖ (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ) := by
  classical
  let W' := (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
  ext ⟨a, e⟩ ⟨b, f⟩
  have hsplit (u : c.FamilyRows S D p) (s : c.ExteriorLabels S D) :
      c.splitGrouped S v (u, s) = (u v, (fun w : {w : c.AugmentedSite S // w ≠ v} ↦ u w.val, s)) := rfl
  unfold groupedEndpointAction
  rw [Matrix.submatrix_apply, hsplit, hsplit]
  unfold endpointAction
  rw [Matrix.kronecker_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.one_apply]
  change _ =
    (∏ w, (Function.update (fun w : c.AugmentedSite S ↦
      (1 : Matrix (c.EndpointRows w.val D p) (c.EndpointRows w.val D p) ℂ)) v W' w)
      (a w) (b w)) * _
  rw [updateProduct (X := fun w : c.AugmentedSite S ↦ c.EndpointRows w.val D p)]
  by_cases h : e = f
  · by_cases hrow : (fun w : {w : c.AugmentedSite S // w ≠ v} ↦ a w.val) =
      (fun w : {w : c.AugmentedSite S // w ≠ v} ↦ b w.val) <;> simp [h, hrow, W']
  · simp [h]

private def restrictedFamily (c : Cut G) (S : Finset V) (W : c.EndpointUnitaries S D p)
    (T : Finset (c.AugmentedSite S)) (v : c.AugmentedSite S) :
    Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ :=
  if v ∈ T then (W v : Matrix _ _ ℂ) else 1

/-- The tensor product of a fixed unitary family comes from a finite sequence
of graph-sample rotations. -/
theorem exists_series_action_eq_family (c : Cut G) (S : Finset V) (W : c.EndpointUnitaries S D p) :
    ∃ as : c.EndpointOperations S D p, c.groupedActionSeries S as =
      c.familyMatrix S (fun v ↦ (W v : Matrix _ _ ℂ)) ⊗ₖ
        (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ) := by
  classical
  have hT (T : Finset (c.AugmentedSite S)) :
      ∃ as : c.EndpointOperations S D p, c.groupedActionSeries S as =
        c.familyMatrix S (c.restrictedFamily S W T) ⊗ₖ
          (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ) := by
    induction T using Finset.induction_on with
    | empty =>
        refine ⟨[], ?_⟩
        have he : c.restrictedFamily S W ∅ = fun _ ↦ 1 := funext fun v ↦
          ite_eq_right (Finset.notMem_empty v)
        rw [he, c.familyMatrix_one, Matrix.one_kronecker_one, groupedActionSeries]
        ext a b
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    | insert v T hv ih =>
        obtain ⟨as, has⟩ := ih
        refine ⟨⟨v, W v⟩ :: as, ?_⟩
        rw [groupedActionSeries, c.groupedEndpointAction_eq_family S v (W v), has,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, c.familyMatrix_mul]
        congr 2
        funext w
        by_cases hw : w = v
        · subst w
          simp [restrictedFamily, hv]
        · simp [restrictedFamily, hw]
  obtain ⟨as, has⟩ := hT Finset.univ
  have he : c.restrictedFamily S W Finset.univ = fun v ↦ (W v : Matrix _ _ ℂ) :=
    funext fun v ↦ ite_eq_left (Finset.mem_univ v)
  rw [he] at has
  exact ⟨as, has⟩

/-- Simultaneous Haar-coordinate conjugation of the grouped density is the
pushforward of a measure-preserving map of the actual graph samples. -/
theorem exists_graph_rotation_for_family (c : Cut G) (U S : Finset V) (hS : S ⊆ U)
    (W : c.EndpointUnitaries S D p) :
    let L := c.familyMatrix S (fun v ↦ (W v : Matrix _ _ ℂ)) ⊗ₖ
      (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ)
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      ∀ z, c.groupedDensity (gaussianGraphRows (R z)) U S =
        L * c.groupedDensity (gaussianGraphRows z) U S * Lᴴ := by
  obtain ⟨as, has⟩ := c.exists_series_action_eq_family S W
  refine ⟨c.rotateGraphSeries S as, c.rotateGraphSeries_measurePreserving S as, fun z ↦ ?_⟩
  have h := c.groupedDensity_rotateSeries U S hS as z
  dsimp only at h
  rw [has] at h
  exact h


end

end PEPSProofs.FrontierFive.Cut
