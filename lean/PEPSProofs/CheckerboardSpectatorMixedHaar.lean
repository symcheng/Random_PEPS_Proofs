import PEPSProofs.CheckerboardSpectatorMixedRotation

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators Matrix Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

universe u

variable {V : Type u} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private abbrev MixedSpectator (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

private structure SpectatorHaarMarginal (A : Type u) where
  measurableSpace : MeasurableSpace A
  measure : @Measure A measurableSpace
  probability : @IsProbabilityMeasure A measurableSpace measure

private def transportHaarMarginal {α β : Type u} (e : α = β) (m : SpectatorHaarMarginal β) :
    SpectatorHaarMarginal α := e.symm ▸ m

private theorem measurable_cast_haarMarginal {α β : Type u} (e : α = β) (m : SpectatorHaarMarginal β) :
    @Measurable α β (transportHaarMarginal e m).measurableSpace m.measurableSpace (cast e) := by
  cases e
  exact measurable_id

private def mixedSpectatorHaarMarginal (c : Cut G) (x : V) (H : Finset V)
    (D p : ℕ) (v : MixedSpectator c x) : SpectatorHaarMarginal (checkerboardMixedSpectatorUnitary c x H D p v) := by
  classical
  let w := c.beforeDeletion (c.fullDeletion x) x rfl v.val
  by_cases hv : v.val.val ∈ H
  · have he : checkerboardMixedSpectatorUnitary c x H D p v = ↥(unitaryGroup (c.ExposedAt w → Fin D) ℂ) := by
      simp only [checkerboardMixedSpectatorUnitary, ite_eq_left hv, w]
    exact transportHaarMarginal he ⟨inferInstance, unitaryHaar _, inferInstance⟩
  · have he : checkerboardMixedSpectatorUnitary c x H D p v = ↥(unitaryGroup (c.EndpointRows w D p) ℂ) := by
      simp only [checkerboardMixedSpectatorUnitary, ite_eq_right hv, w]
    exact transportHaarMarginal he ⟨inferInstance, unitaryHaar _, inferInstance⟩

instance (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) (v : MixedSpectator c x) :
    MeasurableSpace (checkerboardMixedSpectatorUnitary c x H D p v) :=
  (mixedSpectatorHaarMarginal c x H D p v).measurableSpace

/-- Independent Haar laws on the individual full or sharp-slice row spaces. -/
def checkerboardMixedSpectatorHaarLaw (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :
    Measure ((v : MixedSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v) :=
  Measure.pi (fun v ↦ (mixedSpectatorHaarMarginal c x H D p v).measure)

instance (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :
    IsProbabilityMeasure (checkerboardMixedSpectatorHaarLaw c x H D p) := by
  let (v : MixedSpectator c x) := (mixedSpectatorHaarMarginal c x H D p v).probability
  unfold checkerboardMixedSpectatorHaarLaw
  infer_instance

/-- One factor of the independent mixed spectator Haar law. -/
def checkerboardMixedSpectatorMarginal (c : Cut G) (x : V) (H : Finset V) (D p : ℕ)
    (v : MixedSpectator c x) : Measure (checkerboardMixedSpectatorUnitary c x H D p v) :=
  (mixedSpectatorHaarMarginal c x H D p v).measure

instance (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) (v : MixedSpectator c x) :
    IsProbabilityMeasure (checkerboardMixedSpectatorMarginal c x H D p v) :=
  (mixedSpectatorHaarMarginal c x H D p v).probability

theorem checkerboardMixedSpectatorHaarLaw_eq_pi (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :
    checkerboardMixedSpectatorHaarLaw c x H D p =
      Measure.pi (checkerboardMixedSpectatorMarginal c x H D p) := rfl

private theorem measurePreserving_cast_haarMarginal {α β : Type u} (e : α = β) (m : SpectatorHaarMarginal β) :
    @MeasurePreserving α β (transportHaarMarginal e m).measurableSpace m.measurableSpace
      (cast e) (transportHaarMarginal e m).measure m.measure := by
  cases e
  exact @MeasurePreserving.id α m.measurableSpace m.measure

/-- A measured site's marginal is the native virtual-row Haar law. -/
theorem checkerboardMixedSpectatorMarginal_sharp (c : Cut G) (x : V) (H : Finset V)
    (D p : ℕ) (v : MixedSpectator c x) (hv : v.val.val ∈ H) :
    let w := c.beforeDeletion (c.fullDeletion x) x rfl v.val
    ∃ e : checkerboardMixedSpectatorUnitary c x H D p v = ↥(unitaryGroup (c.ExposedAt w → Fin D) ℂ),
      MeasurePreserving (cast e) (checkerboardMixedSpectatorMarginal c x H D p v)
        (unitaryHaar (c.ExposedAt w → Fin D)) := by
  classical
  intro w
  have e : checkerboardMixedSpectatorUnitary c x H D p v = ↥(unitaryGroup (c.ExposedAt w → Fin D) ℂ) := by
    simp only [checkerboardMixedSpectatorUnitary, ite_eq_left hv, w]
  let m : SpectatorHaarMarginal (unitaryGroup (c.ExposedAt w → Fin D) ℂ) :=
    ⟨inferInstance, unitaryHaar _, inferInstance⟩
  have hM : mixedSpectatorHaarMarginal c x H D p v = transportHaarMarginal e m := by
    simp only [mixedSpectatorHaarMarginal, dite_eq_left hv, w, m]
  refine ⟨e, ?_⟩
  change @MeasurePreserving _ _ (mixedSpectatorHaarMarginal c x H D p v).measurableSpace
    m.measurableSpace (cast e) (mixedSpectatorHaarMarginal c x H D p v).measure m.measure
  rw [hM]
  exact measurePreserving_cast_haarMarginal e m

/-- An unmeasured site's marginal is the native full-row Haar law. -/
theorem checkerboardMixedSpectatorMarginal_ordinary (c : Cut G) (x : V) (H : Finset V)
    (D p : ℕ) (v : MixedSpectator c x) (hv : v.val.val ∉ H) :
    let w := c.beforeDeletion (c.fullDeletion x) x rfl v.val
    ∃ e : checkerboardMixedSpectatorUnitary c x H D p v = ↥(unitaryGroup (c.EndpointRows w D p) ℂ),
      MeasurePreserving (cast e) (checkerboardMixedSpectatorMarginal c x H D p v)
        (unitaryHaar (c.EndpointRows w D p)) := by
  classical
  intro w
  have e : checkerboardMixedSpectatorUnitary c x H D p v = ↥(unitaryGroup (c.EndpointRows w D p) ℂ) := by
    simp only [checkerboardMixedSpectatorUnitary, ite_eq_right hv, w]
  let m : SpectatorHaarMarginal (unitaryGroup (c.EndpointRows w D p) ℂ) :=
    ⟨inferInstance, unitaryHaar _, inferInstance⟩
  have hM : mixedSpectatorHaarMarginal c x H D p v = transportHaarMarginal e m := by
    simp only [mixedSpectatorHaarMarginal, dite_eq_right hv, w, m]
  refine ⟨e, ?_⟩
  change @MeasurePreserving _ _ (mixedSpectatorHaarMarginal c x H D p v).measurableSpace
    m.measurableSpace (cast e) (mixedSpectatorHaarMarginal c x H D p v).measure m.measure
  rw [hM]
  exact measurePreserving_cast_haarMarginal e m

private abbrev SpectatorSites (c : Cut G) (x : V) := (checkerboardSpectatorCut c x).selectedEndpoints
private abbrev ActiveSpectatorSet (c : Cut G) (x : V) := {U : Finset V // SpectatorSites c x ⊆ U}

private abbrev SpectatorChildMatrix (c : Cut G) (x : V) (D p : ℕ) :=
  Matrix ((c.fullDeletion x).GroupedLabels (SpectatorSites c x) D p)
    ((c.fullDeletion x).GroupedLabels (SpectatorSites c x) D p) ℂ

private abbrev SpectatorRootFunctional (c : Cut G) (x : V) (D p : ℕ) :=
  gaussianGraphSiteSample G D p x →
    (ActiveSpectatorSet c x → SpectatorChildMatrix c x D p) →
      (ActiveSpectatorSet c x → SpectatorChildMatrix c x D p) → ℝ

variable {D p : ℕ}

/-- The signed functional on the root sample and the ordinary and
Born-defect cavity matrices in the same original Gaussian draw. -/
def checkerboardSpectatorOriginalFunctional (c : Cut G) (x : V) (H : Finset V) (h : H → Fin p)
    (F : SpectatorRootFunctional c x D p) (z : gaussianGraphSamples G D p) : ℝ :=
  let d := c.fullDeletion x
  let S := SpectatorSites c x
  F (z x) (fun U ↦ d.groupedDensity (gaussianGraphRows z) U S)
    (fun U ↦ d.groupedDensity (bornDefectRows (gaussianGraphRows z) H h) U S)

/-- The same functional after explicit mixed Haar conjugation of its cavity
arguments, with the fresh root tensor still from the original sample. -/
def checkerboardSpectatorRotatedFunctional (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (F : SpectatorRootFunctional c x D p)
    (q : ((v : MixedSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v) ×
      gaussianGraphSamples G D p) : ℝ :=
  let d := c.fullDeletion x
  let S := SpectatorSites c x
  let P (v : MixedSpectator c x) := checkerboardMixedSpectatorPair c x hx H h v (q.1 v)
  let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
  let L₀ := d.familyMatrix S (fun v ↦ (P v).1.val) ⊗ₖ J
  let L := d.familyMatrix S (fun v ↦ (P v).2.val) ⊗ₖ J
  F (q.2 x) (fun U ↦ L₀ * d.groupedDensity (gaussianGraphRows q.2) U S * L₀ᴴ)
    (fun U ↦ L * d.groupedDensity (bornDefectRows (gaussianGraphRows q.2) H h) U S * Lᴴ)

set_option maxHeartbeats 900000 in
/-- Independent mixed Haar averaging preserves the original signed
expectation, and its absolute integrability follows from that of the
original signed functional and joint measurability of its explicit
matrix representation. Only the fixed-parameter Gaussian maps enter
the proof. -/
theorem checkerboardSpectator_integral_eq_of_measurable (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (F : SpectatorRootFunctional c x D p)
    (hF : Integrable (checkerboardSpectatorOriginalFunctional c x H h F) (gaussianGraphLaw G D p))
    (hMeas : AEStronglyMeasurable (checkerboardSpectatorRotatedFunctional c x hx H h F)
      ((checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphLaw G D p))) :
    let μ := gaussianGraphLaw G D p
    let ν := checkerboardMixedSpectatorHaarLaw c x H D p
    let f := checkerboardSpectatorOriginalFunctional c x H h F
    let g := checkerboardSpectatorRotatedFunctional c x hx H h F
    Integrable g (ν.prod μ) ∧ (∫ q, g q ∂ν.prod μ) = ∫ z, f z ∂μ := by
  intro μ ν f g
  have hFib (u : (v : MixedSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v) :
      Integrable (fun z ↦ g (u, z)) μ ∧
      (∫ z, ‖g (u, z)‖ ∂μ) = (∫ z, ‖f z‖ ∂μ) ∧
      (∫ z, g (u, z) ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R, hR, hRoot, hState⟩ := checkerboardMixedSpectatorJointRotation c x hx H h u
    have hEq : (fun z ↦ g (u, z)) = f ∘ R := by
      funext z
      dsimp only [g, f, checkerboardSpectatorOriginalFunctional, checkerboardSpectatorRotatedFunctional,
        Function.comp_apply]
      rw [← hRoot z]
      congr 1
      · funext U
        exact (hState U.val U.property z).1.symm
      · funext U
        exact (hState U.val U.property z).2.symm
    have hEqNorm : (fun z ↦ ‖g (u, z)‖) = (fun z ↦ ‖f z‖) ∘ R :=
      congrArg (fun g' z ↦ ‖g' z‖) hEq
    refine ⟨hEq ▸ hR.integrable_comp_of_integrable hF, ?_, ?_⟩
    · rw [hEqNorm]
      have hMapMeas : AEStronglyMeasurable (fun z ↦ ‖f z‖) (Measure.map R μ) := by
        rw [hR.map_eq]
        exact hF.norm.aestronglyMeasurable
      have hMap := integral_map hR.measurable.aemeasurable hMapMeas
      rw [hR.map_eq] at hMap
      exact hMap.symm
    · rw [hEq]
      have hMapMeas : AEStronglyMeasurable f (Measure.map R μ) := by
        rw [hR.map_eq]
        exact hF.aestronglyMeasurable
      have hMap := integral_map hR.measurable.aemeasurable hMapMeas
      rw [hR.map_eq] at hMap
      exact hMap.symm
  have hAvgNorm : Integrable (fun u ↦ ∫ z, ‖g (u, z)‖ ∂μ) ν := by
    simp_rw [(hFib _).2.1]
    exact integrable_const _
  have hInt : Integrable g (ν.prod μ) :=
    (integrable_prod_iff hMeas).mpr ⟨ae_of_all _ fun u ↦ (hFib u).1, hAvgNorm⟩
  refine ⟨hInt, ?_⟩
  rw [integral_prod g hInt]
  simp_rw [(hFib _).2.2]
  simp

private theorem measurable_groupedDensity_of_rows {Ω : Type*} [MeasurableSpace Ω]
    (d : Cut G) (A : Ω → SiteRows G D p) (hA : ∀ v s i, Measurable (fun z ↦ A z v s i))
    (U S : Finset V) : Measurable (fun z ↦ d.groupedDensity (A z) U S) := by
  have hAmp (a : d.CutRows D p) (b : d.BoundaryEdge → Fin D) :
      Measurable (fun z ↦ d.cutAmplitude (A z) U a b) := by
    simp only [Cut.cutAmplitude, Matrix.of_apply]
    refine Finset.measurable_fun_sum _ fun η _ ↦ Finset.measurable_fun_prod _ fun v _ ↦ ?_
    by_cases hv : v.val ∈ U
    · cases ha : a v with
      | inl s =>
        simp only [partialAmplitude, hv, ite_true]
        exact measurable_const.mul (hA v.val s (d.cutAtSite v η b))
      | inr s =>
        simp only [partialAmplitude, hv, ite_true]
        exact measurable_const
    · simp only [partialAmplitude, hv, ite_false]
      exact measurable_const
  have hTrace : Measurable (fun z ↦ (d.cutGram (A z) U).trace) := by
    simp only [Cut.cutGram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact (Complex.continuous_conj.measurable.comp (hAmp j i)).mul (hAmp j i)
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  simp only [Cut.groupedDensity, Matrix.submatrix_apply, Cut.augmentedState, Matrix.smul_apply,
    smul_eq_mul, Cut.augmentedGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Cut.augmentedAmplitude, Matrix.of_apply]
  refine hTrace.inv.mul (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
  exact (Complex.continuous_conj.measurable.comp (hAmp _ _)).mul (hAmp _ _)

omit [DecidableRel G.Adj] in
private theorem measurable_familyMatrix_kronecker {Ω : Type*} [MeasurableSpace Ω]
    (d : Cut G) (S : Finset V)
    (A : Ω → (v : d.AugmentedSite S) → Matrix (d.EndpointRows v.val D p) (d.EndpointRows v.val D p) ℂ)
    (hA : ∀ v, Measurable (fun q ↦ A q v))
    (J : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ) :
    Measurable (fun q ↦ d.familyMatrix S (A q) ⊗ₖ J) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  change Measurable (fun q ↦ (∏ v, A q v (a.1 v) (b.1 v)) * J a.2 b.2)
  refine (Finset.measurable_fun_prod _ fun v _ ↦ ?_).mul measurable_const
  exact (measurable_pi_apply (b.1 v)).comp ((measurable_pi_apply (a.1 v)).comp (hA v))

private theorem measurable_matrixConjugation {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {A B : Ω → Matrix I I ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun q ↦ A q * B q * (A q)ᴴ) := by
  have hA' (i j : I) : Measurable (fun q ↦ A q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  have hB' (i j : I) : Measurable (fun q ↦ B q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact (Finset.measurable_fun_sum _ fun ℓ _ ↦ (hA' i ℓ).mul (hB' ℓ k)).mul
    (Complex.continuous_conj.measurable.comp (hA' j k))

/-- For a measurable signed functional on the root sample and the
child matrices, joint measurability of the rotated functional reduces to
measurability of the lifted unitary at each individual Haar parameter. -/
theorem measurable_checkerboardSpectatorRotatedFunctional_of_local (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (F : SpectatorRootFunctional c x D p)
    (hF : Measurable (fun z : gaussianGraphSiteSample G D p x ×
      ((ActiveSpectatorSet c x → SpectatorChildMatrix c x D p) ×
       (ActiveSpectatorSet c x → SpectatorChildMatrix c x D p)) ↦ F z.1 z.2.1 z.2.2))
    (hP : ∀ v : MixedSpectator c x,
      Measurable (fun W : checkerboardMixedSpectatorUnitary c x H D p v ↦
        ((checkerboardMixedSpectatorPair c x hx H h v W).1.val,
          (checkerboardMixedSpectatorPair c x hx H h v W).2.val))) :
    Measurable (checkerboardSpectatorRotatedFunctional c x hx H h F) := by
  classical
  let d := c.fullDeletion x
  let S := SpectatorSites c x
  let Θ := (v : MixedSpectator c x) → checkerboardMixedSpectatorUnitary c x H D p v
  let P (W : Θ) (v : MixedSpectator c x) := checkerboardMixedSpectatorPair c x hx H h v (W v)
  let J := (1 : Matrix (d.ExteriorLabels S D) (d.ExteriorLabels S D) ℂ)
  let L₀ (W : Θ) := d.familyMatrix S (fun v ↦ (P W v).1.val) ⊗ₖ J
  let L (W : Θ) := d.familyMatrix S (fun v ↦ (P W v).2.val) ⊗ₖ J
  let A₀ (z : gaussianGraphSamples G D p) := gaussianGraphRows z
  let A (z : gaussianGraphSamples G D p) := bornDefectRows (gaussianGraphRows z) H h
  have hA₀ (v : V) (s : Fin p) (i : SiteIndex G D v) : Measurable (fun z ↦ A₀ z v s i) := by
    dsimp only [A₀]
    fun_prop
  have hA (v : V) (s : Fin p) (i : SiteIndex G D v) : Measurable (fun z ↦ A z v s i) := by
    by_cases hv : v ∈ H
    · simpa only [A, bornDefectRows, dite_eq_left hv] using hA₀ v (h ⟨v, hv⟩) i
    · simpa only [A, bornDefectRows, dite_eq_right hv] using hA₀ v s i
  have hL₀ : Measurable L₀ := measurable_familyMatrix_kronecker d S _
    (fun v ↦ measurable_fst.comp ((hP v).comp (measurable_pi_apply v))) J
  have hL : Measurable L := measurable_familyMatrix_kronecker d S _
    (fun v ↦ measurable_snd.comp ((hP v).comp (measurable_pi_apply v))) J
  have hρ₀ : Measurable (fun q : Θ × gaussianGraphSamples G D p ↦ fun U : ActiveSpectatorSet c x ↦
      L₀ q.1 * d.groupedDensity (A₀ q.2) U S * (L₀ q.1)ᴴ) :=
    Measurable.of_eval fun U ↦ measurable_matrixConjugation (hL₀.comp measurable_fst)
      ((measurable_groupedDensity_of_rows d A₀ hA₀ U S).comp measurable_snd)
  have hρ : Measurable (fun q : Θ × gaussianGraphSamples G D p ↦ fun U : ActiveSpectatorSet c x ↦
      L q.1 * d.groupedDensity (A q.2) U S * (L q.1)ᴴ) :=
    Measurable.of_eval fun U ↦ measurable_matrixConjugation (hL.comp measurable_fst)
      ((measurable_groupedDensity_of_rows d A hA U S).comp measurable_snd)
  exact hF.comp (((measurable_pi_apply x).comp measurable_snd).prodMk (hρ₀.prodMk hρ))

private theorem measurable_spectatorLift {Ω : Type*} [MeasurableSpace Ω]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (v : MixedSpectator c x)
    {Q : Ω → Matrix (c.EndpointRows (c.beforeDeletion (c.fullDeletion x) x rfl v.val) D p)
      (c.EndpointRows (c.beforeDeletion (c.fullDeletion x) x rfl v.val) D p) ℂ}
    (hQ : Measurable Q) :
    Measurable (fun w ↦ c.spectatorLift (c.fullDeletion x) x hx rfl v.val (Q w)) := by
  classical
  let d := c.fullDeletion x
  let e := c.spectatorChildRows (D := D) (p := p) d x hx rfl v.val
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  change Measurable (fun w ↦ Q w (e a).1 (e b).1 *
    (1 : Matrix (c.MovedAt d x rfl v.val → Fin D) (c.MovedAt d x rfl v.val → Fin D) ℂ) (e a).2 (e b).2)
  exact ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hQ)).mul measurable_const

private theorem measurable_sharpSliceUnitary_val {R : Type*} [Fintype R] [DecidableEq R] (s : Fin p) :
    Measurable (fun W : unitaryGroup R ℂ ↦ (checkerboardSharpSliceUnitary s W).val) := by
  apply Measurable.of_eval
  rintro ⟨a, i⟩
  apply Measurable.of_eval
  rintro ⟨b, j⟩
  simp only [checkerboardSharpSliceUnitary, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  split
  · by_cases ha : a = s
    · simpa only [ite_eq_left ha] using (TensorPower.continuous_unitary_apply R i j).measurable
    · simp only [ite_eq_right ha]
      exact measurable_const
  · exact measurable_const

private theorem measurable_repeatedSharp_val {R : Type*} [Fintype R] [DecidableEq R] :
    Measurable (fun W : unitaryGroup R ℂ ↦ (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ W.val) := by
  apply Measurable.of_eval
  rintro ⟨a, i⟩
  apply Measurable.of_eval
  rintro ⟨b, j⟩
  change Measurable (fun W : unitaryGroup R ℂ ↦ (1 : Matrix (Fin p) (Fin p) ℂ) a b * W.val i j)
  exact measurable_const.mul (TensorPower.continuous_unitary_apply R i j).measurable

set_option maxHeartbeats 1000000 in
/-- Both local matrices in the mixed conjugation depend measurably on
exactly their chosen ordinary or sharp-slice Haar coordinate. -/
theorem measurable_checkerboardMixedSpectatorPair_val (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (v : MixedSpectator c x) :
    Measurable (fun W : checkerboardMixedSpectatorUnitary c x H D p v ↦
      ((checkerboardMixedSpectatorPair c x hx H h v W).1.val,
       (checkerboardMixedSpectatorPair c x hx H h v W).2.val)) := by
  classical
  let d := c.fullDeletion x
  let w := c.beforeDeletion d x rfl v.val
  let X := checkerboardMixedSpectatorUnitary c x H D p v
  by_cases hv : v.val.val ∈ H
  · let Y := ↥(unitaryGroup (c.ExposedAt w → Fin D) ℂ)
    have he : X = Y := by simp only [X, Y, w, d, checkerboardMixedSpectatorUnitary, ite_eq_left hv]
    let M : SpectatorHaarMarginal Y := ⟨inferInstance, unitaryHaar _, inferInstance⟩
    have hM : mixedSpectatorHaarMarginal c x H D p v = transportHaarMarginal he M := by
      dsimp only [mixedSpectatorHaarMarginal]
      split
      · rfl
      · contradiction
    have hCast : Measurable (cast he) := by
      change @Measurable X Y (mixedSpectatorHaarMarginal c x H D p v).measurableSpace M.measurableSpace (cast he)
      rw [hM]
      exact measurable_cast_haarMarginal he M
    let s := h ⟨v.val.val, hv⟩
    let A₀ (W : Y) := c.spectatorLift d x hx rfl v.val (checkerboardSharpSliceUnitary s W).val
    let A (W : Y) := c.spectatorLift d x hx rfl v.val ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ W.val)
    have hA₀ : Measurable A₀ := measurable_spectatorLift c x hx v (measurable_sharpSliceUnitary_val s)
    have hA : Measurable A := measurable_spectatorLift c x hx v (measurable_repeatedSharp_val (p := p))
    have hEq : (fun W : X ↦ ((checkerboardMixedSpectatorPair c x hx H h v W).1.val,
        (checkerboardMixedSpectatorPair c x hx H h v W).2.val)) =
        fun W ↦ (A₀ (cast he W), A (cast he W)) := by
      funext W
      dsimp only [checkerboardMixedSpectatorPair]
      split
      · exact Prod.ext (c.spectatorLiftUnitary_val d x hx rfl v.val _)
          (c.spectatorLiftUnitary_val d x hx rfl v.val _)
      · contradiction
    rw [hEq]
    exact (hA₀.prodMk hA).comp hCast
  · let Y := ↥(unitaryGroup (c.EndpointRows w D p) ℂ)
    have he : X = Y := by simp only [X, Y, w, d, checkerboardMixedSpectatorUnitary, ite_eq_right hv]
    let M : SpectatorHaarMarginal Y := ⟨inferInstance, unitaryHaar _, inferInstance⟩
    have hM : mixedSpectatorHaarMarginal c x H D p v = transportHaarMarginal he M := by
      dsimp only [mixedSpectatorHaarMarginal]
      split
      · contradiction
      · rfl
    have hCast : Measurable (cast he) := by
      change @Measurable X Y (mixedSpectatorHaarMarginal c x H D p v).measurableSpace M.measurableSpace (cast he)
      rw [hM]
      exact measurable_cast_haarMarginal he M
    let A (W : Y) := c.spectatorLift d x hx rfl v.val W.val
    have hVal : Measurable (fun W : Y ↦ W.val) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (TensorPower.continuous_unitary_apply (c.EndpointRows w D p) i j).measurable
    have hA : Measurable A := measurable_spectatorLift c x hx v hVal
    have hEq : (fun W : X ↦ ((checkerboardMixedSpectatorPair c x hx H h v W).1.val,
        (checkerboardMixedSpectatorPair c x hx H h v W).2.val)) =
        fun W ↦ (A (cast he W), A (cast he W)) := by
      funext W
      dsimp only [checkerboardMixedSpectatorPair]
      split
      · contradiction
      · exact Prod.ext (c.spectatorLiftUnitary_val d x hx rfl v.val _)
          (c.spectatorLiftUnitary_val d x hx rfl v.val _)
    rw [hEq]
    exact (hA.prodMk hA).comp hCast

/-- Every measurable integrable functional of the actual root sample and the two
cavity families has the same expectation after the independent mixed Haar rotations. -/
theorem checkerboardSpectator_integral_eq (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (F : SpectatorRootFunctional c x D p)
    (hΦ : Measurable (fun z : gaussianGraphSiteSample G D p x ×
      ((ActiveSpectatorSet c x → SpectatorChildMatrix c x D p) ×
       (ActiveSpectatorSet c x → SpectatorChildMatrix c x D p)) ↦ F z.1 z.2.1 z.2.2))
    (hF : Integrable (checkerboardSpectatorOriginalFunctional c x H h F) (gaussianGraphLaw G D p)) :
    let μ := gaussianGraphLaw G D p
    let ν := checkerboardMixedSpectatorHaarLaw c x H D p
    let f := checkerboardSpectatorOriginalFunctional c x H h F
    let g := checkerboardSpectatorRotatedFunctional c x hx H h F
    Integrable g (ν.prod μ) ∧ (∫ q, g q ∂ν.prod μ) = ∫ z, f z ∂μ :=
  checkerboardSpectator_integral_eq_of_measurable c x hx H h F hF
    (measurable_checkerboardSpectatorRotatedFunctional_of_local c x hx H h F hΦ
      (measurable_checkerboardMixedSpectatorPair_val c x hx H h)).aestronglyMeasurable

end PEPSProofs.ReadoutBorn
