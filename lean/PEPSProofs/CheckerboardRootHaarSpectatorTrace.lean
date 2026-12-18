import PEPSProofs.CheckerboardRootHaarAction

/-! The actual mixed spectator rotations preserve the unnormalized cut
traces as well as the normalized conditional cavity families. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem cutGram_trace_eq_endpointGram_trace (c : Cut G) (A : SiteRows G D p)
    (U S : Finset V) (hS : S ⊆ U) (v : c.AugmentedSite S) :
    (c.cutGram A U).trace =
      ((c.endpointAmplitude A U S v)ᴴ * c.endpointAmplitude A U S v).trace := by
  classical
  rw [c.endpointGram_eq_augmentedGram A U S v]
  rw [Matrix.trace_submatrix_equiv, ← Matrix.trace_partialTraceRight, c.partialTrace_augmentedGram A U S hS]

/-- The unnormalized trace of a surviving cut is invariant under a
unitary on the active endpoint rows. -/
theorem checkerboardCutGram_rotateEndpoint_trace (c : Cut G) (A : SiteRows G D p)
    (U S : Finset V) (hS : S ⊆ U) (v : c.AugmentedSite S)
    (W : unitaryGroup (c.EndpointRows v.val D p) ℂ) :
    (c.cutGram (c.rotatedEndpointRows v.val W.val A) U).trace = (c.cutGram A U).trace := by
  classical
  rw [cutGram_trace_eq_endpointGram_trace c _ U S hS v,
    cutGram_trace_eq_endpointGram_trace c A U S hS v,
    c.endpointGram_rotate A U S v (hS v.property) W.val]
  let E := c.endpointAction S v W.val
  have hW : W.valᴴ * W.val = 1 := Unitary.star_mul_self_of_mem W.prop
  have hE : Eᴴ * E = 1 := by
    simp only [E, Cut.endpointAction, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hW, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [Matrix.trace_mul_cycle]
  exact congrArg Matrix.trace (by rw [← Matrix.mul_assoc, hE, Matrix.one_mul])

private theorem groupedDensity_rotate_rows (c : Cut G) (A : SiteRows G D p) (U S : Finset V)
    (hS : S ⊆ U) (v : c.AugmentedSite S) (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ) :
    let L := c.groupedEndpointAction S v W
    c.groupedDensity (c.rotatedEndpointRows v.val W.val A) U S = L * c.groupedDensity A U S * Lᴴ := by
  classical
  dsimp only [Cut.groupedEndpointAction]
  rw [c.groupedDensity_eq_endpointNormalized _ U S hS v, c.groupedDensity_eq_endpointNormalized A U S hS v,
    c.endpointNormalized_rotate A U S v (hS v.property) W]
  let e := c.splitGrouped (D := D) (p := p) S v
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  rfl

private def selectedFamilyAction (c : Cut G) (S : Finset V) (W : c.EndpointUnitaries S D p)
    (T : Finset (c.AugmentedSite S)) :
    Matrix (c.GroupedLabels S D p) (c.GroupedLabels S D p) ℂ := by
  classical
  exact c.familyMatrix S (fun v ↦ if v ∈ T then (W v).val else 1) ⊗ₖ
    (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ)

private theorem selectedFamilyAction_empty (c : Cut G) (S : Finset V) (W : c.EndpointUnitaries S D p) :
    selectedFamilyAction c S W ∅ = 1 := by
  classical
  unfold selectedFamilyAction
  have hOne : (fun v : c.AugmentedSite S ↦ if v ∈ (∅ : Finset _) then (W v).val else 1) = fun _ ↦ 1 :=
    funext fun v ↦ ite_eq_right (Finset.notMem_empty v)
  rw [hOne, c.familyMatrix_one, Matrix.one_kronecker_one]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem selectedFamilyAction_insert (c : Cut G) (S : Finset V) (W : c.EndpointUnitaries S D p)
    (T : Finset (c.AugmentedSite S)) (v : c.AugmentedSite S) (hv : v ∉ T) :
    c.groupedEndpointAction S v (W v) * selectedFamilyAction c S W T = selectedFamilyAction c S W (insert v T) := by
  classical
  rw [c.groupedEndpointAction_eq_family S v (W v)]
  unfold selectedFamilyAction
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, c.familyMatrix_mul]
  congr 2
  funext w
  by_cases hw : w = v
  · subst w
    simp [hv]
  · simp [hw]

private abbrev SpectatorSites (c : Cut G) (x : V) := (checkerboardSpectatorCut c x).selectedEndpoints
private abbrev ChildSpectator (c : Cut G) (x : V) := (c.fullDeletion x).AugmentedSite (SpectatorSites c x)

set_option maxHeartbeats 1900000 in
/-- A family of compatible original and Born row rotations has a common
realization on the Gaussian sample. Every site outside the family stays fixed. -/
theorem checkerboardFamilyRotation_invariant (d : Cut G) (S H : Finset V) (h : H → Fin p)
    (W₀ W₁ : d.EndpointUnitaries S D p)
    (hW : ∀ (v : d.AugmentedSite S) (A : SiteRows G D p),
      bornDefectRows (d.rotatedEndpointRows v.val (W₀ v).val A) H h =
        d.rotatedEndpointRows v.val (W₁ v).val (bornDefectRows A H h)) :
    let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    let L₀ := d.familyMatrix S (fun v ↦ (W₀ v).val) ⊗ₖ J
    let L := d.familyMatrix S (fun v ↦ (W₁ v).val) ⊗ₖ J
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧ (∀ z x, x ∉ S → R z x = z x) ∧
      (∀ f : gaussianGraphSamples G D p → ℝ,
        (∀ (v : d.AugmentedSite S) z, f (d.rotateGraphEndpoint v.val (W₀ v) z) = f z) →
        ∀ z, f (R z) = f z) ∧
      ∀ U, S ⊆ U → ∀ z,
        let A := gaussianGraphRows z
        let A' := gaussianGraphRows (R z)
        let B := bornDefectRows A H h
        let B' := bornDefectRows A' H h
        (d.cutGram A' U).trace = (d.cutGram A U).trace ∧
        (d.cutGram B' U).trace = (d.cutGram B U).trace ∧
        d.groupedDensity A' U S = L₀ * d.groupedDensity A U S * L₀ᴴ ∧
        d.groupedDensity B' U S = L * d.groupedDensity B U S * Lᴴ := by
  classical
  intro J L₀ L
  have hPartial (T : Finset (d.AugmentedSite S)) :
      ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
        MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧ (∀ z x, x ∉ S → R z x = z x) ∧
        (∀ f : gaussianGraphSamples G D p → ℝ,
          (∀ (v : d.AugmentedSite S) z, f (d.rotateGraphEndpoint v.val (W₀ v) z) = f z) →
          ∀ z, f (R z) = f z) ∧
        ∀ U, S ⊆ U → ∀ z,
          let A := gaussianGraphRows z
          let A' := gaussianGraphRows (R z)
          let B := bornDefectRows A H h
          let B' := bornDefectRows A' H h
          (d.cutGram A' U).trace = (d.cutGram A U).trace ∧
          (d.cutGram B' U).trace = (d.cutGram B U).trace ∧
          d.groupedDensity A' U S = selectedFamilyAction d S W₀ T * d.groupedDensity A U S *
            (selectedFamilyAction d S W₀ T)ᴴ ∧
          d.groupedDensity B' U S = selectedFamilyAction d S W₁ T * d.groupedDensity B U S *
            (selectedFamilyAction d S W₁ T)ᴴ := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨id, MeasurePreserving.id _, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
      intro U _ z
      simp only [id_eq, selectedFamilyAction_empty, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        and_self]
    | insert v T hv ih =>
      obtain ⟨R, hR, hRoot, hInv, hAction⟩ := ih
      let R' := d.rotateGraphEndpoint v.val (W₀ v) ∘ R
      refine ⟨R', (d.rotateGraphEndpoint_measurePreserving v.val (W₀ v)).comp hR, ?_, ?_, ?_⟩
      · intro z x hxS
        have hne : x ≠ v.val.val := fun e ↦ hxS (e.symm ▸ v.property)
        have hOff : R' z x = R z x := splitFreshVertex_symm_off_root _ _ ⟨x, hne⟩
        exact hOff.trans (hRoot z x hxS)
      · exact fun f hf z ↦ (hf v (R z)).trans (hInv f hf z)
      · intro U hU z A A' B B'
        let Aᵣ := gaussianGraphRows (R z)
        let Bᵣ := bornDefectRows Aᵣ H h
        have hA' : A' = d.rotatedEndpointRows v.val (W₀ v).val Aᵣ :=
          d.rotateGraphEndpoint_rows v.val (W₀ v) (R z)
        have hB' : B' = d.rotatedEndpointRows v.val (W₁ v).val Bᵣ :=
          congrArg (fun A ↦ bornDefectRows A H h) hA' |>.trans
            (hW v Aᵣ)
        have hStep := hAction U hU z
        have hTrace₀ := checkerboardCutGram_rotateEndpoint_trace d Aᵣ U S hU v (W₀ v)
        have hTrace₁ := checkerboardCutGram_rotateEndpoint_trace d Bᵣ U S hU v (W₁ v)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hA']
          exact hTrace₀.trans hStep.1
        · rw [hB']
          exact hTrace₁.trans hStep.2.1
        · rw [hA', groupedDensity_rotate_rows d Aᵣ U S hU v (W₀ v)]
          rw [show d.groupedDensity Aᵣ U S = _ from hStep.2.2.1,
            ← selectedFamilyAction_insert d S W₀ T v hv, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc, A]
        · rw [hB', groupedDensity_rotate_rows d Bᵣ U S hU v (W₁ v)]
          rw [show d.groupedDensity Bᵣ U S = _ from hStep.2.2.2,
            ← selectedFamilyAction_insert d S W₁ T v hv, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc, A, B]
  obtain ⟨R, hR, hRoot, hInv, hState⟩ := hPartial Finset.univ
  refine ⟨R, hR, hRoot, hInv, ?_⟩
  intro U hU z
  simpa only [selectedFamilyAction, Finset.mem_univ, ite_true] using hState U hU z

theorem checkerboardFamilyRotation_cutTraces (d : Cut G) (S H : Finset V) (h : H → Fin p)
    (W₀ W₁ : d.EndpointUnitaries S D p)
    (hW : ∀ (v : d.AugmentedSite S) (A : SiteRows G D p),
      bornDefectRows (d.rotatedEndpointRows v.val (W₀ v).val A) H h =
        d.rotatedEndpointRows v.val (W₁ v).val (bornDefectRows A H h)) :
    let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    let L₀ := d.familyMatrix S (fun v ↦ (W₀ v).val) ⊗ₖ J
    let L := d.familyMatrix S (fun v ↦ (W₁ v).val) ⊗ₖ J
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧ (∀ z x, x ∉ S → R z x = z x) ∧
      ∀ U, S ⊆ U → ∀ z,
        let A := gaussianGraphRows z
        let A' := gaussianGraphRows (R z)
        let B := bornDefectRows A H h
        let B' := bornDefectRows A' H h
        (d.cutGram A' U).trace = (d.cutGram A U).trace ∧
        (d.cutGram B' U).trace = (d.cutGram B U).trace ∧
        d.groupedDensity A' U S = L₀ * d.groupedDensity A U S * L₀ᴴ ∧
        d.groupedDensity B' U S = L * d.groupedDensity B U S * Lᴴ := by
  obtain ⟨R, hR, hfix, _, h⟩ := checkerboardFamilyRotation_invariant d S H h W₀ W₁ hW
  exact ⟨R, hR, hfix, h⟩

set_option maxHeartbeats 1900000 in
/-- The same mixed spectator action simultaneously realizes the two
physical row conjugations and preserves the two unnormalized cavity
traces. In particular the actual exterior weight remains unchanged. -/
theorem checkerboardMixedSpectatorJointRotation_cutTraces (c : Cut G) (x : V) (hx : x ∉ c.removed)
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
        let A := gaussianGraphRows z
        let A' := gaussianGraphRows (R z)
        let B := bornDefectRows A H h
        let B' := bornDefectRows A' H h
        (d.cutGram A' U).trace = (d.cutGram A U).trace ∧
        (d.cutGram B' U).trace = (d.cutGram B U).trace ∧
        d.groupedDensity A' U S = L₀ * d.groupedDensity A U S * L₀ᴴ ∧
        d.groupedDensity B' U S = L * d.groupedDensity B U S * Lᴴ := by
  classical
  intro d S P J L₀ L
  let W₀ : d.EndpointUnitaries S D p := fun v ↦ (P v).1
  let W₁ : d.EndpointUnitaries S D p := fun v ↦ (P v).2
  have hxS : x ∉ S := by simp [S, checkerboardSpectatorCut_endpoints]
  obtain ⟨R, hR, hfixed, hState⟩ := checkerboardFamilyRotation_cutTraces d S H h W₀ W₁
    (fun v ↦ checkerboardMixedSpectatorPair_bornDefectRows c x hx H h v (W v))
  exact ⟨R, hR, fun z ↦ hfixed z x hxS, hState⟩

private abbrev ActiveSpectatorSet (c : Cut G) (x : V) := {U : Finset V // SpectatorSites c x ⊆ U}
private abbrev RetainedRows (c : Cut G) (x : V) (D : ℕ) := D ^ (c.profile x).2 * D ^ (c.profile x).1

set_option maxHeartbeats 1700000 in
/-- For every fixed root and mixed spectator Haar parameter, the actual
weighted graph signed term has exactly the stated transformed root and
cavity inputs on a single law-preserving Gaussian draw. -/
theorem checkerboardRootSpectator_weighted_signed [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : ActiveSpectatorSet c x) (hxU : x ∈ U.val)
    (q : c.ContactCoordinate x D) (W : unitaryGroup (Fin (RetainedRows c x D)) ℂ)
    (Q : ∀ v, checkerboardMixedSpectatorUnitary c x H D p v) :
    let d := c.fullDeletion x
    let S := SpectatorSites c x
    let s := h ⟨x, hxH⟩
    let P (v : ChildSpectator c x) := checkerboardMixedSpectatorPair c x hx H h v (Q v)
    let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
    let L₀ := d.familyMatrix S (fun v ↦ (P v).1.val) ⊗ₖ J
    let L := d.familyMatrix S (fun v ↦ (P v).2.val) ⊗ₖ J
    let F := checkerboardGraphMeasuredSignedFunctional c x hx s U U' U q
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      ∀ z,
        let y := R z
        let A := gaussianGraphRows z
        let B := bornDefectRows A H h
        let A₁ := gaussianGraphRows y
        let B₁ := bornDefectRows A₁ H h
        let X := checkerboardInsertion c x hx (activeGram B₁ x)
        let X₀ := checkerboardInsertion c x hx (activeGram A₁ x)
        bornTiltWeight A₁ H (U.val \ d.removed) h *
          checkerboardGraphSignedTerm c x X X₀ (d.cutState B₁ U.val) (d.cutState B₁ U'.val)
            (d.cutState A₁ U.val) (c.contactCoordinateEquiv x hx q) =
        bornTiltWeight A H (U.val \ d.removed) h *
          F (checkerboardRootSliceAction c x hx s (star W) (z x))
            (fun V ↦ L₀ * d.groupedDensity A V.val S * L₀ᴴ)
            (fun V ↦ L * d.groupedDensity B V.val S * Lᴴ) := by
  intro d S s P J L₀ L F
  obtain ⟨R, hR, hRoot, hState⟩ := checkerboardMixedSpectatorJointRotation_cutTraces c x hx H h Q
  let Pᵣ := checkerboardGraphRootHaarAction c x hx s W ∘ R
  refine ⟨Pᵣ, (checkerboardGraphRootHaarAction_measurePreserving c x hx s W).comp hR, ?_⟩
  intro z y A B A₁ B₁ X X₀
  have hCut := hState U.val U.property z
  dsimp only at hCut
  have hWeight : bornTiltWeight A₁ H (U.val \ d.removed) h = bornTiltWeight A H (U.val \ d.removed) h := by
    change bornTiltWeight (gaussianGraphRows (checkerboardGraphRootHaarAction c x hx s W (R z)))
      H (U.val \ d.removed) h = _
    rw [checkerboardGraphRootHaarAction_exteriorWeight c x hx s W (R z) (NeZero.ne D),
      bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d,
      partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d, hCut.1, hCut.2.1]
  have hRoot' : y x = checkerboardRootSliceAction c x hx s (star W) (z x) := by
    change checkerboardGraphRootHaarAction c x hx s W (R z) x = _
    have hAt : checkerboardGraphRootHaarAction c x hx s W (R z) x =
        checkerboardRootSliceAction c x hx s (star W) (R z x) :=
      splitFreshVertex_symm_root x _
    rw [hAt, hRoot]
  have hGrouped (V : ActiveSpectatorSet c x) :
      d.groupedDensity A₁ V.val S = L₀ * d.groupedDensity A V.val S * L₀ᴴ ∧
      d.groupedDensity B₁ V.val S = L * d.groupedDensity B V.val S * Lᴴ := by
    have hG := checkerboardGraphRootHaarAction_groupedDensities c x hx s W (R z) H V.val S h
    have hS' := hState V.val V.property z
    exact ⟨hG.1.trans hS'.2.2.1, hG.2.trans hS'.2.2.2⟩
  rw [hWeight]
  congr 1
  have hTerm := checkerboardGraphMeasuredSignedFunctional_eq_actual c x hx H h hxH U U' U hxU q y
  dsimp only at hTerm
  rw [← hTerm]
  dsimp only [checkerboardSpectatorOriginalFunctional]
  change F (y x) (fun V ↦ d.groupedDensity A₁ V.val S) (fun V ↦ d.groupedDensity B₁ V.val S) = _
  rw [hRoot', show (fun V : ActiveSpectatorSet c x ↦ d.groupedDensity A₁ V.val S) =
    (fun V ↦ L₀ * d.groupedDensity A V.val S * L₀ᴴ) from funext (fun V ↦ (hGrouped V).1),
    show (fun V : ActiveSpectatorSet c x ↦ d.groupedDensity B₁ V.val S) =
    (fun V ↦ L * d.groupedDensity B V.val S * Lᴴ) from funext (fun V ↦ (hGrouped V).2)]

private abbrev MixedParameter (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : ChildSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v

private abbrev CavityArray (c : Cut G) (x : V) (D p : ℕ) :=
  ActiveSpectatorSet c x → Matrix ((c.fullDeletion x).GroupedLabels (SpectatorSites c x) D p)
    ((c.fullDeletion x).GroupedLabels (SpectatorSites c x) D p) ℂ

/-- The two cavity families after the explicit mixed spectator rotations. -/
def checkerboardMixedRotatedCavityArrays (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (a : MixedParameter c x H D p × gaussianGraphSamples G D p) :
    CavityArray c x D p × CavityArray c x D p :=
  let d := c.fullDeletion x
  let S := SpectatorSites c x
  let A := gaussianGraphRows a.2
  let B := bornDefectRows A H h
  let P (v : ChildSpectator c x) := checkerboardMixedSpectatorPair c x hx H h v (a.1 v)
  let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
  let L₀ := d.familyMatrix S (fun v ↦ (P v).1.val) ⊗ₖ J
  let L := d.familyMatrix S (fun v ↦ (P v).2.val) ⊗ₖ J
  (fun V ↦ L₀ * d.groupedDensity A V.val S * L₀ᴴ, fun V ↦ L * d.groupedDensity B V.val S * Lᴴ)

private abbrev RootSpectatorParameter (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  unitaryGroup (Fin (RetainedRows c x D)) ℂ × MixedParameter c x H D p

/-- Independent Haar rotations on the retained root rows and on all the
mixed spectator row groups. -/
def checkerboardRootSpectatorHaarLaw (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :
    Measure (RootSpectatorParameter c x H D p) :=
  (unitaryHaar (Fin (RetainedRows c x D))).prod (checkerboardMixedSpectatorHaarLaw c x H D p)

instance (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :
    IsProbabilityMeasure (checkerboardRootSpectatorHaarLaw c x H D p) := by
  unfold checkerboardRootSpectatorHaarLaw
  infer_instance

/-- A signed cross summand of the actual graph, weighted by the true
history ratio on the smaller cut. -/
def checkerboardWeightedGraphSignedTerm (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (U U' : ActiveSpectatorSet c x)
    (q : c.ContactCoordinate x D) (z : gaussianGraphSamples G D p) : ℝ :=
  let d := c.fullDeletion x
  let A := gaussianGraphRows z
  let B := bornDefectRows A H h
  let X := checkerboardInsertion c x hx (activeGram B x)
  let X₀ := checkerboardInsertion c x hx (activeGram A x)
  bornTiltWeight A H (U.val \ d.removed) h *
    checkerboardGraphSignedTerm c x X X₀ (d.cutState B U.val) (d.cutState B U'.val) (d.cutState A U.val)
      (c.contactCoordinateEquiv x hx q)

/-- The explicit jointly rotated representation of the weighted signed
graph term, with its original true-history weight. -/
def checkerboardWeightedRootSpectatorSignedTerm (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (s : Fin p) (U U' : ActiveSpectatorSet c x)
    (q : c.ContactCoordinate x D) (a : RootSpectatorParameter c x H D p × gaussianGraphSamples G D p) : ℝ :=
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (a.1.2, a.2)
  let F := checkerboardGraphMeasuredSignedFunctional c x hx s U U' U q
  bornTiltWeight (gaussianGraphRows a.2) H (U.val \ (c.fullDeletion x).removed) h *
    F (checkerboardRootSliceAction c x hx s (star a.1.1) (a.2 x)) M.1 M.2

set_option maxHeartbeats 1550000 in
/-- Exact joint root and spectator Haar averaging for the true-prefix
weighted signed graph term. Integrability and joint measurability are
the inputs to Fubini, so the witnesses at individual Haar parameters
do not need to be selected measurably. -/
theorem checkerboardRootSpectator_weighted_signed_integral [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : ActiveSpectatorSet c x) (hxU : x ∈ U.val) (q : c.ContactCoordinate x D)
    (hInt : Integrable (checkerboardWeightedGraphSignedTerm c x hx H h U U' q) (gaussianGraphLaw G D p))
    (hMeas : AEStronglyMeasurable
      (checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' q)
      ((checkerboardRootSpectatorHaarLaw c x H D p).prod (gaussianGraphLaw G D p))) :
    let ν := checkerboardRootSpectatorHaarLaw c x H D p
    let μ := gaussianGraphLaw G D p
    let f := checkerboardWeightedGraphSignedTerm c x hx H h U U' q
    let g := checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' q
    Integrable g (ν.prod μ) ∧ (∫ a, g a ∂ν.prod μ) = ∫ z, f z ∂μ := by
  intro ν μ f g
  have hFib (b : RootSpectatorParameter c x H D p) :
      Integrable (fun z ↦ g (b, z)) μ ∧
      (∫ z, ‖g (b, z)‖ ∂μ) = (∫ z, ‖f z‖ ∂μ) ∧
      (∫ z, g (b, z) ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R, hR, hZR⟩ := checkerboardRootSpectator_weighted_signed c x hx H h hxH U U' hxU q b.1 b.2
    have hEq : (fun z ↦ g (b, z)) = f ∘ R := funext fun z ↦ (hZR z).symm
    have hEqNorm : (fun z ↦ ‖g (b, z)‖) = (fun z ↦ ‖f z‖) ∘ R :=
      congrArg (fun F z ↦ ‖F z‖) hEq
    refine ⟨hEq ▸ hR.integrable_comp_of_integrable hInt, ?_, ?_⟩
    · rw [hEqNorm]
      have hM : AEStronglyMeasurable (fun z ↦ ‖f z‖) (Measure.map R μ) := by
        rw [hR.map_eq]
        exact hInt.norm.aestronglyMeasurable
      have hMap := integral_map hR.aemeasurable hM
      rw [hR.map_eq] at hMap
      exact hMap.symm
    · rw [hEq]
      have hM : AEStronglyMeasurable f (Measure.map R μ) := by
        rw [hR.map_eq]
        exact hInt.aestronglyMeasurable
      have hMap := integral_map hR.aemeasurable hM
      rw [hR.map_eq] at hMap
      exact hMap.symm
  have hAvgNorm : Integrable (fun b ↦ ∫ z, ‖g (b, z)‖ ∂μ) ν := by
    simp_rw [(hFib _).2.1]
    exact integrable_const _
  have hI : Integrable g (ν.prod μ) :=
    (integrable_prod_iff hMeas).mpr ⟨ae_of_all _ fun b ↦ (hFib b).1, hAvgNorm⟩
  refine ⟨hI, ?_⟩
  rw [integral_prod g hI]
  simp_rw [(hFib _).2.2]
  simp

private theorem measurable_sample_of_coordinates {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {f : Ω → Sample I} (hf : ∀ i, Measurable (fun z ↦ coordinate i (f z))) : Measurable f := by
  let E := QICLean.HaarProjection.sampleEquiv (ι := I)
  let g (z : Ω) := (E (f z)).ofLp
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    have hEq (z : Ω) : coordinate i (f z) = (Real.sqrt 2 : ℂ)⁻¹ * g z i := by
      simpa only [E, g, Pi.smul_apply, smul_eq_mul] using
        congrFun (QICLean.HaarProjection.coordinate_eq (f z)) i
    have hR : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by norm_num))
    have h (z : Ω) : g z i = (Real.sqrt 2 : ℂ) * coordinate i (f z) := by
      rw [hEq, ← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    simp_rw [h]
    exact (hf i).const_mul (Real.sqrt 2 : ℂ)
  have hEq : f = fun z ↦ E.symm (WithLp.toLp 2 (g z)) := by
    funext z
    simp only [g, WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]
  rw [hEq]
  exact E.symm.continuous.measurable.comp ((WithLp.measurable_toLp 2 _).comp hg)

private theorem measurable_block_unitary_entry {n k : ℕ}
    (e : Fin n ≃ Fin p × Fin k) (s : Fin p) (a b : Fin n) :
    Measurable (fun W : unitaryGroup (Fin k) ℂ ↦ (checkerboardFullRootRowUnitary e s (star W)).val a b) := by
  generalize ha : e a = a'
  generalize hb : e b = b'
  rcases a' with ⟨t, i⟩
  rcases b' with ⟨u, j⟩
  change Measurable (fun W : unitaryGroup (Fin k) ℂ ↦
    (checkerboardSharpSliceUnitary s (star W)).val (e a) (e b))
  rw [ha, hb]
  simp only [checkerboardSharpSliceUnitary, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  by_cases htu : t = u
  · simp only [ite_eq_left htu]
    by_cases hts : t = s
    · simp only [ite_eq_left hts]
      exact Complex.continuous_conj.measurable.comp (TensorPower.continuous_unitary_apply (Fin k) j i).measurable
    · simp only [ite_eq_right hts]
      exact measurable_const
  · simp only [ite_eq_right htu]
    exact measurable_const

private theorem measurable_native_supported_rotation {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    {n k : ℕ} (e : Fin n ≃ Fin p × Fin k) (E : Sample J ≃ₗᵢ[ℝ] Sample (Fin n × I)) (s : Fin p) :
    Measurable (fun a : unitaryGroup (Fin k) ℂ × Sample J ↦
      E.symm (FrontierFive.Cut.rotateEndpointSample (checkerboardFullRootRowUnitary e s (star a.1)) (E a.2))) := by
  apply E.symm.continuous.measurable.comp
  apply measurable_sample_of_coordinates
  rintro ⟨i, j⟩
  simp only [FrontierFive.Cut.rotateEndpointSample_coordinate]
  refine Finset.measurable_fun_sum _ fun b _ ↦ ?_
  have hCoord : Measurable (fun z : Sample (Fin n × I) ↦ coordinate (b, j) z) := by
    simp only [coordinate_apply]
    fun_prop
  exact ((measurable_block_unitary_entry e s i b).comp measurable_fst).mul
    ((hCoord.comp E.continuous.measurable).comp measurable_snd)

/-- The chosen root row action depends jointly measurably on the retained
Haar unitary and the original native Gaussian root coordinates. -/
theorem measurable_checkerboardRootSliceAction_joint (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (s : Fin p) :
    Measurable (fun a : unitaryGroup (Fin (RetainedRows c x D)) ℂ × gaussianGraphSiteSample G D p x ↦
      checkerboardRootSliceAction c x hx s (star a.1) a.2) := by
  classical
  unfold checkerboardRootSliceAction
  simp only [LinearIsometryEquiv.trans_apply]
  apply measurable_native_supported_rotation

set_option maxHeartbeats 850000 in
private theorem measurable_mixedRotatedCavityTest (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) {F : CavityArray c x D p × CavityArray c x D p → ℂ}
    (hF : Measurable F) :
    Measurable (fun a ↦ F (checkerboardMixedRotatedCavityArrays c x hx H h a)) := by
  let Fᵣ (_ : gaussianGraphSiteSample G D p x) (M₀ M : CavityArray c x D p) := (F (M₀, M)).re
  let Fᵢ (_ : gaussianGraphSiteSample G D p x) (M₀ M : CavityArray c x D p) := (F (M₀, M)).im
  have hR : Measurable (checkerboardSpectatorRotatedFunctional c x hx H h Fᵣ) :=
    measurable_checkerboardSpectatorRotatedFunctional_of_local c x hx H h Fᵣ
      (Complex.continuous_re.measurable.comp (hF.comp measurable_snd))
      (measurable_checkerboardMixedSpectatorPair_val c x hx H h)
  have hI : Measurable (checkerboardSpectatorRotatedFunctional c x hx H h Fᵢ) :=
    measurable_checkerboardSpectatorRotatedFunctional_of_local c x hx H h Fᵢ
      (Complex.continuous_im.measurable.comp (hF.comp measurable_snd))
      (measurable_checkerboardMixedSpectatorPair_val c x hx H h)
  change Measurable (fun a ↦ (F (checkerboardMixedRotatedCavityArrays c x hx H h a)).re) at hR
  change Measurable (fun a ↦ (F (checkerboardMixedRotatedCavityArrays c x hx H h a)).im) at hI
  have hOut := (Complex.continuous_ofReal.measurable.comp hR).add
    ((Complex.continuous_ofReal.measurable.comp hI).mul_const Complex.I)
  change Measurable (fun a ↦ ((F (checkerboardMixedRotatedCavityArrays c x hx H h a)).re : ℂ) +
    ((F (checkerboardMixedRotatedCavityArrays c x hx H h a)).im : ℂ) * Complex.I) at hOut
  simpa only [Complex.re_add_im] using hOut

theorem measurable_checkerboardMixedRotatedCavityArrays (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) : Measurable (checkerboardMixedRotatedCavityArrays (D := D) c x hx H h) := by
  let M := checkerboardMixedRotatedCavityArrays (D := D) c x hx H h
  change Measurable (fun a ↦ ((M a).1, (M a).2))
  apply Measurable.prodMk
  · apply Measurable.of_eval fun V ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact measurable_mixedRotatedCavityTest (D := D) c x hx H h (F := fun M ↦ M.1 V i j)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply V).comp measurable_fst)))
  · apply Measurable.of_eval fun V ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact measurable_mixedRotatedCavityTest (D := D) c x hx H h (F := fun M ↦ M.2 V i j)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply V).comp measurable_snd)))

end PEPSProofs.ReadoutBorn
