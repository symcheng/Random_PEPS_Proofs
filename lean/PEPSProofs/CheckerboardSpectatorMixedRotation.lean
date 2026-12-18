import PEPSProofs.CheckerboardSpectatorRankOne

/-! Joint actual-sample spectator rotations at ordinary and sharp sites. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

universe u

variable {V : Type u} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev SpectatorSites (c : Cut G) (x : V) :=
  (checkerboardSpectatorCut c x).selectedEndpoints

private abbrev ChildSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (SpectatorSites c x)

/-- The pre-deletion ordinary spectator unitary has its whole physical row
register. A sharp spectator's unitary acts only on its selected slice. -/
def checkerboardMixedSpectatorUnitary (c : Cut G) (x : V) (H : Finset V) (D p : ℕ)
    (v : ChildSpectator c x) : Type u :=
  let w := c.beforeDeletion (c.fullDeletion x) x rfl v.val
  if v.val.val ∈ H then ↥(Matrix.unitaryGroup (c.ExposedAt w → Fin D) ℂ)
  else ↥(Matrix.unitaryGroup (c.EndpointRows w D p) ℂ)

private def repeatedSharpUnitary {J : Type*} [Fintype J] [DecidableEq J]
    (p : ℕ) (W : Matrix.unitaryGroup J ℂ) : Matrix.unitaryGroup (Fin p × J) ℂ :=
  ⟨(1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ W.val, Matrix.kronecker_mem_unitary (one_mem _) W.prop⟩

private def unitaryAdapt {J : Type*} {d d' : DecidableEq J} {f f' : Fintype J}
    (W : ↥(@Matrix.unitaryGroup J d f ℂ _ _)) : ↥(@Matrix.unitaryGroup J d' f' ℂ _ _) :=
  ⟨W.val, by
    have hd : d = d' := Subsingleton.elim _ _
    have hf : f = f' := Subsingleton.elim _ _
    cases hd
    cases hf
    exact W.prop⟩

private abbrev ParentSpectator (c : Cut G) (x : V) (v : ChildSpectator c x) :=
  c.beforeDeletion (c.fullDeletion x) x rfl v.val

private def liftSpectatorUnitary (c : Cut G) (x : V) (hx : x ∉ c.removed) (v : ChildSpectator c x)
    (W : Matrix.unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ) :
    Matrix.unitaryGroup ((c.fullDeletion x).EndpointRows v.val D p) ℂ :=
  c.spectatorLiftUnitary (c.fullDeletion x) x hx rfl v.val W

private def sharpSpectatorPair (c : Cut G) (x : V) (hx : x ∉ c.removed) (v : ChildSpectator c x)
    (s : Fin p) (W : Matrix.unitaryGroup (c.ExposedAt (ParentSpectator c x v) → Fin D) ℂ) :
    Matrix.unitaryGroup ((c.fullDeletion x).EndpointRows v.val D p) ℂ ×
      Matrix.unitaryGroup ((c.fullDeletion x).EndpointRows v.val D p) ℂ :=
  (liftSpectatorUnitary c x hx v (unitaryAdapt (checkerboardSharpSliceUnitary s W)),
    liftSpectatorUnitary c x hx v (unitaryAdapt (repeatedSharpUnitary p W)))

set_option maxHeartbeats 650000 in
/-- The lift of a mixed spectator rotation on the original sample and the
corresponding lift on the replicated Born rows, in that order. -/
def checkerboardMixedSpectatorPair (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x)
    (W : checkerboardMixedSpectatorUnitary c x H D p v) :
    Matrix.unitaryGroup ((c.fullDeletion x).EndpointRows v.val D p) ℂ ×
      Matrix.unitaryGroup ((c.fullDeletion x).EndpointRows v.val D p) ℂ := by
  classical
  let w := ParentSpectator c x v
  by_cases hv : v.val.val ∈ H
  · let U : Matrix.unitaryGroup (c.ExposedAt w → Fin D) ℂ := by
      simpa only [checkerboardMixedSpectatorUnitary, ite_eq_left hv] using W
    exact sharpSpectatorPair c x hx v (h ⟨v.val.val, hv⟩) U
  · let U : Matrix.unitaryGroup (c.EndpointRows w D p) ℂ := by
      simpa only [checkerboardMixedSpectatorUnitary, ite_eq_right hv] using W
    exact (liftSpectatorUnitary c x hx v U, liftSpectatorUnitary c x hx v U)

/-- The Born-side lift at a sharp spectator uses the virtual rotation
on each repeated copy of the fixed physical row. -/
theorem checkerboardMixedSpectatorPair_sharp_born_lift (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x) (hv : v.val.val ∈ H)
    (e : checkerboardMixedSpectatorUnitary c x H D p v =
      ↥(unitaryGroup (c.ExposedAt (ParentSpectator c x v) → Fin D) ℂ))
    (W : checkerboardMixedSpectatorUnitary c x H D p v) :
    (checkerboardMixedSpectatorPair c x hx H h v W).2.val =
      c.spectatorLift (c.fullDeletion x) x hx rfl v.val
        ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (cast e W).val) := by
  classical
  let V₀ : unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ :=
    unitaryAdapt (repeatedSharpUnitary p (cast e W))
  have hP : (checkerboardMixedSpectatorPair c x hx H h v W).2 = liftSpectatorUnitary c x hx v V₀ := by
    simp only [checkerboardMixedSpectatorPair, dite_eq_left hv, sharpSpectatorPair, V₀]
    rfl
  exact (congrArg Subtype.val hP).trans (c.spectatorLiftUnitary_val (c.fullDeletion x) x hx rfl v.val V₀)

/-- The ordinary Born-side lift leaves only the newly exposed labels
outside the original endpoint row rotation. -/
theorem checkerboardMixedSpectatorPair_ordinary_born_lift (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x) (hv : v.val.val ∉ H)
    (e : checkerboardMixedSpectatorUnitary c x H D p v =
      ↥(unitaryGroup (c.EndpointRows (ParentSpectator c x v) D p) ℂ))
    (W : checkerboardMixedSpectatorUnitary c x H D p v) :
    (checkerboardMixedSpectatorPair c x hx H h v W).2.val =
      c.spectatorLift (c.fullDeletion x) x hx rfl v.val (cast e W).val := by
  classical
  have hP : (checkerboardMixedSpectatorPair c x hx H h v W).2 = liftSpectatorUnitary c x hx v (cast e W) := by
    simp only [checkerboardMixedSpectatorPair, dite_eq_right hv]
    rfl
  exact (congrArg Subtype.val hP).trans
    (c.spectatorLiftUnitary_val (c.fullDeletion x) x hx rfl v.val (cast e W))

private theorem bornDefectRows_rotateOrdinary (c : Cut G) (w : c.Remaining)
    (A : SiteRows G D p) (H : Finset V) (h : H → Fin p) (hw : w.val ∉ H)
    (W : Matrix (c.EndpointRows w D p) (c.EndpointRows w D p) ℂ) :
    bornDefectRows (c.rotatedEndpointRows w W A) H h =
      c.rotatedEndpointRows w W (bornDefectRows A H h) := by
  classical
  funext v s i
  by_cases hv : v = w.val
  · subst v
    simp only [bornDefectRows, Cut.rotatedEndpointRows, dite_eq_right hw, Function.update_self]
  · simp only [bornDefectRows, Cut.rotatedEndpointRows, Function.update_of_ne hv]

private theorem rotatedEndpointRows_lift_eq_parent (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (v : ChildSpectator c x) (A : SiteRows G D p)
    (W : Matrix.unitaryGroup (c.EndpointRows (c.beforeDeletion (c.fullDeletion x) x rfl v.val) D p) ℂ) :
    (c.fullDeletion x).rotatedEndpointRows v.val
        (c.spectatorLiftUnitary (c.fullDeletion x) x hx rfl v.val W).val A =
      c.rotatedEndpointRows (c.beforeDeletion (c.fullDeletion x) x rfl v.val) W.val A := by
  let d := c.fullDeletion x
  have hW := c.spectatorLiftUnitary_val d x hx rfl v.val W
  calc
    _ = d.rotatedEndpointRows v.val (c.spectatorLift d x hx rfl v.val W.val) A :=
      congrArg (fun Q ↦ d.rotatedEndpointRows v.val Q A) hW
    _ = _ := (c.rotatedEndpointRows_spectatorLift d x hx rfl v.val W.val A).symm

private theorem bornDefectRows_rotateLiftSharp (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x) (hv : v.val.val ∈ H)
    (U : Matrix.unitaryGroup (c.ExposedAt (ParentSpectator c x v) → Fin D) ℂ) (A : SiteRows G D p) :
    let P := sharpSpectatorPair c x hx v (h ⟨v.val.val, hv⟩) U
    bornDefectRows ((c.fullDeletion x).rotatedEndpointRows v.val P.1.val A) H h =
      (c.fullDeletion x).rotatedEndpointRows v.val P.2.val (bornDefectRows A H h) := by
  let w := ParentSpectator c x v
  let W₀ : Matrix.unitaryGroup (c.EndpointRows w D p) ℂ :=
    unitaryAdapt (checkerboardSharpSliceUnitary (h ⟨v.val.val, hv⟩) U)
  let W₁ : Matrix.unitaryGroup (c.EndpointRows w D p) ℂ := unitaryAdapt (repeatedSharpUnitary p U)
  calc
    _ = bornDefectRows (c.rotatedEndpointRows w W₀.val A) H h :=
      congrArg (fun B ↦ bornDefectRows B H h) (rotatedEndpointRows_lift_eq_parent c x hx v A W₀)
    _ = c.rotatedEndpointRows w W₁.val (bornDefectRows A H h) :=
      checkerboardBornDefectRows_rotateSharpSlice c w A H h hv U
    _ = _ := (rotatedEndpointRows_lift_eq_parent c x hx v (bornDefectRows A H h) W₁).symm

set_option maxHeartbeats 950000 in
/-- Forming the actual sharp history commutes with each mixed rotation.
The pre-history action uses the original Gaussian row space. -/
theorem checkerboardMixedSpectatorPair_bornDefectRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : ChildSpectator c x)
    (W : checkerboardMixedSpectatorUnitary c x H D p v) (A : SiteRows G D p) :
    let d := c.fullDeletion x
    let P := checkerboardMixedSpectatorPair c x hx H h v W
    bornDefectRows (d.rotatedEndpointRows v.val P.1.val A) H h =
      d.rotatedEndpointRows v.val P.2.val (bornDefectRows A H h) := by
  classical
  intro d P
  let w := ParentSpectator c x v
  dsimp only [P, checkerboardMixedSpectatorPair]
  split
  · exact bornDefectRows_rotateLiftSharp c x hx H h v _ _ A
  · rename_i hv
    let Q : Matrix.unitaryGroup (c.EndpointRows w D p) ℂ := by
      simpa only [checkerboardMixedSpectatorUnitary, ite_eq_right hv] using W
    calc
      _ = bornDefectRows (c.rotatedEndpointRows w Q.val A) H h :=
        congrArg (fun B ↦ bornDefectRows B H h) (rotatedEndpointRows_lift_eq_parent c x hx v A Q)
      _ = c.rotatedEndpointRows w Q.val (bornDefectRows A H h) :=
        bornDefectRows_rotateOrdinary c w A H h hv Q.val
      _ = _ := (rotatedEndpointRows_lift_eq_parent c x hx v (bornDefectRows A H h) Q).symm

private theorem groupedDensity_rotateRows (d : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (hS : S ⊆ U) (v : d.AugmentedSite S) (W : Matrix.unitaryGroup (d.EndpointRows v.val D p) ℂ) :
    let L := d.groupedEndpointAction S v W
    d.groupedDensity (d.rotatedEndpointRows v.val W.val A) U S = L * d.groupedDensity A U S * Lᴴ := by
  classical
  dsimp only [Cut.groupedEndpointAction]
  rw [d.groupedDensity_eq_endpointNormalized _ U S hS v,
    d.groupedDensity_eq_endpointNormalized A U S hS v,
    d.endpointNormalized_rotate A U S v (hS v.property) W]
  let e := d.splitGrouped (D := D) (p := p) S v
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  rfl

private abbrev spectatorOperations (d : Cut G) (S : Finset V) (sites : List (d.AugmentedSite S))
    (W : d.EndpointUnitaries S D p) : d.EndpointOperations S D p := sites.map fun v ↦ ⟨v, W v⟩

set_option maxHeartbeats 650000 in
private theorem exists_commonSpectatorSeries (d : Cut G) (S : Finset V)
    (T : Finset (d.AugmentedSite S)) :
    ∃ sites : List (d.AugmentedSite S), ∀ W : d.EndpointUnitaries S D p,
      d.groupedActionSeries S (spectatorOperations d S sites W) =
        d.familyMatrix S (fun v ↦ if v ∈ T then (W v).val else 1) ⊗ₖ
          (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      refine ⟨[], fun W ↦ ?_⟩
      have hOne : (fun v : d.AugmentedSite S ↦ if v ∈ (∅ : Finset _) then (W v).val else 1) =
          fun _ ↦ 1 := funext fun v ↦ ite_eq_right (Finset.notMem_empty v)
      rw [hOne, d.familyMatrix_one, Matrix.one_kronecker_one]
      apply Matrix.ext
      intro a b
      by_cases hab : a = b <;> simp [Cut.groupedActionSeries, Matrix.one_apply, hab]
  | insert v T hv ih =>
      obtain ⟨sites, hsites⟩ := ih
      refine ⟨v :: sites, fun W ↦ ?_⟩
      change d.groupedEndpointAction S v (W v) * d.groupedActionSeries S (spectatorOperations d S sites W) = _
      rw [d.groupedEndpointAction_eq_family S v (W v), hsites W,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, d.familyMatrix_mul]
      congr 2
      funext w
      by_cases hw : w = v
      · subst w
        simp [hv]
      · simp [hw]

private theorem mixedSpectatorSeries_fixesRoot (d : Cut G) (S : Finset V) (x : V) (hxS : x ∉ S)
    (sites : List (d.AugmentedSite S)) (W : d.EndpointUnitaries S D p) (z : gaussianGraphSamples G D p) :
    d.rotateGraphSeries S (spectatorOperations d S sites W) z x = z x := by
  induction sites with
  | nil => rfl
  | cons v sites ih =>
      have hv : x ≠ v.val.val := fun he ↦ hxS (he.symm ▸ v.property)
      change d.rotateGraphEndpoint v.val (W v) (d.rotateGraphSeries S (spectatorOperations d S sites W) z) x = _
      rw [show d.rotateGraphEndpoint v.val (W v) (d.rotateGraphSeries S (spectatorOperations d S sites W) z) x =
        d.rotateGraphSeries S (spectatorOperations d S sites W) z x from
          splitFreshVertex_symm_off_root _ _ ⟨x, hv⟩]
      exact ih

set_option maxHeartbeats 750000 in
private theorem groupedDensityBorn_rotateMixedSeries (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (W : ∀ v, checkerboardMixedSpectatorUnitary c x H D p v)
    (U : Finset V) (hS : SpectatorSites c x ⊆ U) (sites : List (ChildSpectator c x))
    (z : gaussianGraphSamples G D p) :
    let d := c.fullDeletion x
    let S := SpectatorSites c x
    let P (v : ChildSpectator c x) := checkerboardMixedSpectatorPair c x hx H h v (W v)
    let R := d.rotateGraphSeries S (spectatorOperations d S sites fun v ↦ (P v).1)
    let L := d.groupedActionSeries S (spectatorOperations d S sites fun v ↦ (P v).2)
    d.groupedDensity (bornDefectRows (gaussianGraphRows (R z)) H h) U S =
      L * d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U S * Lᴴ := by
  induction sites with
  | nil =>
      intro d S P R L
      simp [R, L, Cut.rotateGraphSeries, Cut.groupedActionSeries]
  | cons v sites ih =>
      intro d S P R L
      let next := d.rotateGraphSeries S (spectatorOperations d S sites fun v ↦ (P v).1) z
      let M := d.groupedActionSeries S (spectatorOperations d S sites fun v ↦ (P v).2)
      have hi : d.groupedDensity (bornDefectRows (gaussianGraphRows next) H h) U S =
          M * d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U S * Mᴴ := ih
      change d.groupedDensity (bornDefectRows
        (gaussianGraphRows (d.rotateGraphEndpoint v.val (P v).1 next)) H h) U S = _
      rw [d.rotateGraphEndpoint_rows, checkerboardMixedSpectatorPair_bornDefectRows c x hx H h v (W v),
        groupedDensity_rotateRows d _ U S hS v (P v).2, hi]
      change _ = (d.groupedEndpointAction S v (P v).2 * M) * _ * (d.groupedEndpointAction S v (P v).2 * M)ᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

set_option maxHeartbeats 750000 in
/-- A single measure-preserving transformation of the actual Gaussian draw
realizes every mixed spectator action, fixes the fresh tensor, and gives
both ordinary and Born-conditional child conjugations on the same sample. -/
theorem checkerboardMixedSpectatorJointRotation (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (W : ∀ v, checkerboardMixedSpectatorUnitary c x H D p v) :
    let d := c.fullDeletion x
    let S := SpectatorSites c x
    let P (v : ChildSpectator c x) := checkerboardMixedSpectatorPair c x hx H h v (W v)
    let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    let L₀ := d.familyMatrix S (fun v ↦ (P v).1.val) ⊗ₖ J
    let L := d.familyMatrix S (fun v ↦ (P v).2.val) ⊗ₖ J
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧ (∀ z, R z x = z x) ∧
      ∀ U, S ⊆ U → ∀ z,
        (d.groupedDensity (gaussianGraphRows (R z)) U S = L₀ * d.groupedDensity (gaussianGraphRows z) U S * L₀ᴴ) ∧
        d.groupedDensity (bornDefectRows (gaussianGraphRows (R z)) H h) U S =
          L * d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U S * Lᴴ := by
  classical
  intro d S P J L₀ L
  obtain ⟨sites, hsites⟩ := exists_commonSpectatorSeries (D := D) (p := p) d S Finset.univ
  simp only [Finset.mem_univ, ite_true] at hsites
  let W₀ (v : ChildSpectator c x) := (P v).1
  let W₁ (v : ChildSpectator c x) := (P v).2
  have hxS : x ∉ S := by simp [S, checkerboardSpectatorCut_endpoints]
  refine ⟨d.rotateGraphSeries S (spectatorOperations d S sites W₀),
    d.rotateGraphSeries_measurePreserving S _, mixedSpectatorSeries_fixesRoot d S x hxS sites W₀, ?_⟩
  intro U hS z
  constructor
  · have h₀ := d.groupedDensity_rotateSeries U S hS (spectatorOperations d S sites W₀) z
    dsimp only at h₀
    rw [hsites W₀] at h₀
    exact h₀
  · have h₁ := groupedDensityBorn_rotateMixedSeries c x hx H h W U hS sites z
    dsimp only at h₁
    rw [hsites W₁] at h₁
    exact h₁

end PEPSProofs.ReadoutBorn
