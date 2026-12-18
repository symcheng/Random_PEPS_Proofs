import PEPSProofs.CheckerboardAdaptiveProtocol

/-! True Born and ball kernels along a realized adaptive branch. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (normalizedMass transcript finiteTV recordMass stoppedRecord)

/-- Uniform expected one-step TV under a true Born prefix on the color.
The expectation and the sum use standard physical coordinates. -/
def CheckerboardBallStepBound (L D p : ℕ) [NeZero L] [Fact (1 < L)]
    (color : Set (TorusVertex L L)) (r : ℕ) (B : ℝ) : Prop :=
  let G := torusGraph L L
  ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L),
    (↑H : Set (TorusVertex L L)) ⊆ color → v ∈ color → v ∉ H →
    (∫ z, ∑ y : H → Fin p, checkerboardFrozenHistoryError (gaussianGraphRows z)
      H y v (checkerboardBallMask v r) ∂gaussianGraphLaw G D p) ≤ B

namespace CheckerboardAdaptiveProtocol

variable {L D p m : ℕ} [NeZero L] [Fact (1 < L)] {color : Set (TorusVertex L L)}
variable (Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color)

def rotatedRows {t : ℕ} (ht : t < m) (h : Fin t → Fin p) (hl : checkerboardProtocolLive Q.stop h)
    (A : SquareTorusRows L D p) : SquareTorusRows L D p :=
  basisRows (fun v ↦ denseBathBasisUnitary (Q.bases ht h hl v)) A

/-- The exact or ball-approximated next-outcome weights. Both kernels
give the same dummy law after the first stop. -/
def weights (A : SquareTorusRows L D p) (radius : Option ℕ) (t : ℕ)
    (h : Fin t → Fin p) : Fin p → ℝ := by
  classical
  exact if ht : t < m then if hl : checkerboardProtocolLive Q.stop h then
    match radius with
    | none => sharpOrderedWeight (Q.rotatedRows ht h hl A) (Q.sites ht h hl) t h
    | some r => checkerboardOrderedWeight (Q.rotatedRows ht h hl A) (Q.sites ht h hl) r t h
    else fun _ ↦ 1 else fun _ ↦ 1

/-- An earlier exact kernel is unchanged upon freezing the whole live
branch. The later basis choices only rotate registers traced at the
earlier step. -/
theorem exactWeights_prefix {s t : ℕ} (A : SquareTorusRows L D p) (ht : t < m)
    (h : Fin t → Fin p) (hs : s ≤ t) (hl : checkerboardProtocolLive Q.stop h) :
    let h' := checkerboardHistoryPrefix h hs
    Q.weights A none s h' =
      sharpOrderedWeight (Q.rotatedRows ht h hl A) (Q.sites ht h hl) s h' := by
  intro h'
  let ht' := lt_of_le_of_lt hs ht
  have hl' : checkerboardProtocolLive Q.stop h' :=
    checkerboardProtocolLive_prefix Q.stop h hs hl
  simp only [weights, dite_eq_left ht', dite_eq_left hl']
  funext a
  simp only [sharpOrderedWeight, dite_eq_left (Nat.lt_succ_self s),
    dite_eq_left (Nat.lt_succ_of_le hs)]
  have he : sharpOrderedPrefix (Q.sites ht' h' hl') (Nat.le_refl _) =
      Q.sites ht' h' hl' := by
    apply Function.Embedding.ext
    intro i
    rfl
  rw [he, ← Q.sites_prefix ht h hs hl]
  apply partialContraction_bornDefect_basisRows_congr
  intro v hv
  exact congrArg denseBathBasisUnitary (Q.bases_prefix ht h hs hl hv)

/-- On a live history, the product of earlier adaptive probabilities is
the exact Born mass in the frozen order and bases. -/
theorem truePrefix_eq_frozen {t : ℕ} (A : SquareTorusRows L D p) (ht : t < m)
    (h : Fin t → Fin p) (hl : checkerboardProtocolLive Q.stop h) (hp : p ≠ 0)
    (hPos : ∀ H y, 0 < partialContraction (bornDefectRows (Q.rotatedRows ht h hl A) H y)
      Finset.univ) :
    transcript (fun n g ↦ normalizedMass (Q.weights A none n g)) t h =
      sharpOrderedHistoryMass (Q.rotatedRows ht h hl A)
        (sharpOrderedPrefix (Q.sites ht h hl) (Nat.le_succ t)) h := by
  let A' := Q.rotatedRows ht h hl A
  let e := Q.sites ht h hl
  calc
    _ = transcript (fun n g ↦ normalizedMass (sharpOrderedWeight A' e n g)) t h := by
      apply SequentialSampling.transcript_congr_along_history
      intro i
      let g := checkerboardHistoryPrefix h i.isLt.le
      change normalizedMass (Q.weights A none i g) (h i) =
        normalizedMass (sharpOrderedWeight A' e i g) (h i)
      rw [Q.exactWeights_prefix A ht h i.isLt.le hl]
    _ = _ := transcript_sharpOrderedWeight A' hp e (Nat.le_succ t) h hPos

theorem rotatedRows_ae_pos {t : ℕ} (ht : t < m) (h : Fin t → Fin p)
    (hl : checkerboardProtocolLive Q.stop h) (hD : D ≠ 0) (hp : p ≠ 0) :
    let G := torusGraph L L
    ∀ᵐ z ∂gaussianGraphLaw G D p, ∀ H y U,
      0 < partialContraction (bornDefectRows (Q.rotatedRows ht h hl (gaussianGraphRows z)) H y) U := by
  intro G
  let W := fun v ↦ denseBathBasisUnitary (Q.bases ht h hl v)
  have hPos : ∀ᵐ z ∂gaussianGraphLaw G D p, ∀ H y U,
      0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    apply ae_all_iff.mpr
    intro H
    exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos (G := G) hD hp H y
  simpa only [gaussianGraphRows_basisSample, rotatedRows, W] using
    (basisSample_measurePreserving (G := G) (D := D) W).quasiMeasurePreserving.ae hPos

theorem weights_ae_pos (radius : Option ℕ) (hD : D ≠ 0) (hp : p ≠ 0) :
    ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p, ∀ t h a,
      0 < Q.weights (gaussianGraphRows z) radius t h a := by
  classical
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro h
  by_cases ht : t < m
  · by_cases hl : checkerboardProtocolLive Q.stop h
    · filter_upwards [Q.rotatedRows_ae_pos ht h hl hD hp] with z hz a
      simp only [weights, dite_eq_left ht, dite_eq_left hl]
      cases radius with
      | none =>
        simp only [sharpOrderedWeight, dite_eq_left (Nat.lt_succ_self t)]
        exact hz _ _ _
      | some r => exact checkerboardOrderedWeight_pos _ _ r hz t h a
    · exact Filter.Eventually.of_forall fun z a ↦ by
        simpa only [weights, dite_eq_left ht, dite_eq_right hl] using zero_lt_one
  · exact Filter.Eventually.of_forall fun z a ↦ by
      simpa only [weights, dite_eq_right ht] using zero_lt_one

def kernel (A : SquareTorusRows L D p) (radius : Option ℕ) (t : ℕ)
    (h : Fin t → Fin p) : Fin p → ℝ :=
  normalizedMass (Q.weights A radius t h)

/-- The exact kernel assigns the physical Born probability to any branch
through its last real measurement, including a branch stopping immediately
after that measurement. -/
theorem trueBornPrefix_succ {t : ℕ} (A : SquareTorusRows L D p) (ht : t < m)
    (h : Fin (t + 1) → Fin p) (hl : checkerboardProtocolLive Q.stop (Fin.init h)) (hp : p ≠ 0)
    (hPos : ∀ H y, 0 < partialContraction (bornDefectRows (Q.rotatedRows ht (Fin.init h) hl A) H y)
      Finset.univ) :
    transcript (Q.kernel A none) (t + 1) h =
      denseBathOrderedBasisHistoryMass (Q.bases ht (Fin.init h) hl) A (Q.sites ht (Fin.init h) hl) h := by
  let A' := Q.rotatedRows ht (Fin.init h) hl A
  let e := Q.sites ht (Fin.init h) hl
  have he : sharpOrderedPrefix e (Nat.le_refl _) = e := by
    apply Function.Embedding.ext
    intro i
    rfl
  calc
    _ = transcript (fun n g ↦ normalizedMass (sharpOrderedWeight A' e n g)) (t + 1) h := by
      apply SequentialSampling.transcript_congr_along_history
      intro i
      have hi : i.val ≤ t := by omega
      let g := checkerboardHistoryPrefix (Fin.init h) hi
      change normalizedMass (Q.weights A none i g) (h i) =
        normalizedMass (sharpOrderedWeight A' e i g) (h i)
      rw [Q.exactWeights_prefix A ht (Fin.init h) hi hl]
    _ = _ := by
      rw [transcript_sharpOrderedWeight A' hp e (Nat.le_refl _) h hPos, he,
        denseBathOrderedBasisHistoryMass_eq]
      rfl

variable [NeZero p]

/-- Gaussian rotation and label symmetry turn the expected error of
the frozen experiment into the per-label budget for a live branch. -/
theorem liveWeightedError_integral_le {r t : ℕ} {B : ℝ} (hD : D ≠ 0)
    (ht : t < m) (h : Fin t → Fin p) (hl : checkerboardProtocolLive Q.stop h)
    (hBound : CheckerboardBallStepBound L D p color r B) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let E (z : gaussianGraphSamples G D p) :=
      transcript (Q.kernel (gaussianGraphRows z) none) t h *
        finiteTV (Q.kernel (gaussianGraphRows z) none t h) (Q.kernel (gaussianGraphRows z) (some r) t h)
    Integrable E μ ∧ (∫ z, E z ∂μ) ≤ B / (p : ℝ) ^ t := by
  intro G μ E
  let e := Q.sites ht h hl
  let prev := sharpOrderedPrefix e (Nat.le_succ t)
  let H := reportedSites prev
  let y := sharpOrderedLabels prev h
  let v := e (Fin.last t)
  let U := checkerboardBallMask v r
  let W := fun v ↦ denseBathBasisUnitary (Q.bases ht h hl v)
  let S := basisSample (G := G) (D := D) W
  let F (z : gaussianGraphSamples G D p) :=
    checkerboardFrozenHistoryError (gaussianGraphRows z) H y v U
  have hv : v ∉ H := checkerboardPrefix_fresh e (Nat.lt_succ_self t)
  have hH : (↑H : Set (TorusVertex L L)) ⊆ color := by
    intro w hw
    change w ∈ reportedSites prev at hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    exact Q.sites_mem_color ht h hl i.castSucc
  have hvColor : v ∈ color := Q.sites_mem_color ht h hl (Fin.last t)
  have hEq : E =ᵐ[μ] F ∘ S := by
    filter_upwards [Q.rotatedRows_ae_pos ht h hl hD (NeZero.ne p)] with z hz
    let A := gaussianGraphRows z
    let A' := Q.rotatedRows ht h hl A
    have hHist := Q.truePrefix_eq_frozen A ht h hl (NeZero.ne p) (fun H a ↦ hz H a Finset.univ)
    change transcript (Q.kernel A none) t h *
      finiteTV (Q.kernel A none t h) (Q.kernel A (some r) t h) = (F ∘ S) z
    rw [show transcript (Q.kernel A none) t h = sharpOrderedHistoryMass A' prev h from hHist]
    simp only [kernel, weights, dite_eq_left ht, dite_eq_left hl]
    rw [checkerboardOrderedStep_eq_frozen A' e r (Nat.lt_succ_self t) h]
    simp only [Function.comp_apply, F, S, gaussianGraphRows_basisSample, rotatedRows, A', W, A]
    rfl
  have hMP := basisSample_measurePreserving (G := G) (D := D) W
  have hInt (a : H → Fin p) : Integrable (fun z : gaussianGraphSamples G D p ↦
      checkerboardFrozenHistoryError (gaussianGraphRows z) H a v U) μ :=
    checkerboardFrozenHistoryError_integrable hD H a v hv U
  refine ⟨(hMP.integrable_comp_of_integrable (hInt y)).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq]
  change (∫ z, F (S z) ∂μ) ≤ _
  rw [hMP.integral_comp' F]
  have hCount : H.card = t := by simp [H, reportedSites]
  rw [← hCount]
  exact checkerboardFrozenHistoryError_integral_le H y v hv U hInt (hBound H v hH hvColor hv)

/-- Under the uniform local error budget, the exact and ball-approximated
laws of the adaptive stopped record differ by at most the desired TV
threshold outside an input event of the stated probability. -/
theorem stoppedLaw_bad_measure_le {r : ℕ} {B ε η : ℝ} (hD : D ≠ 0) (hB : 0 ≤ B)
    (hε : 0 < ε) (hBudget : (m : ℝ) * B ≤ ε * η)
    (hBound : CheckerboardBallStepBound L D p color r B) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let f := stoppedRecord (n := m) Q.stop
    μ.real {z | ε < finiteTV
      (recordMass f (transcript (Q.kernel (gaussianGraphRows z) none) m))
      (recordMass f (transcript (Q.kernel (gaussianGraphRows z) (some r)) m))} ≤ η := by
  classical
  intro G μ f
  let P (z : gaussianGraphSamples G D p) := Q.kernel (gaussianGraphRows z) none
  let Y (z : gaussianGraphSamples G D p) := Q.kernel (gaussianGraphRows z) (some r)
  have hK : ∀ᵐ z ∂μ, (∀ t h a, 0 ≤ P z t h a) ∧
      (∀ t h a, 0 ≤ Y z t h a) ∧ (∀ t h, ∑ a, Y z t h a = 1) := by
    filter_upwards [Q.weights_ae_pos none hD (NeZero.ne p), Q.weights_ae_pos (some r) hD (NeZero.ne p)]
      with z hP hY
    exact ⟨fun t h a ↦ (SequentialSampling.normalizedMass_pos _ (hP t h) a).le,
      fun t h a ↦ (SequentialSampling.normalizedMass_pos _ (hY t h) a).le,
      fun t h ↦ SequentialSampling.sum_normalizedMass _ (hY t h)⟩
  refine SequentialSampling.adaptiveTranscript_bad_measure_le μ P Y f hK hε hBudget ?_
  intro t ht h
  by_cases hl : checkerboardProtocolLive Q.stop h
  · exact Q.liveWeightedError_integral_le hD ht h hl hBound
  · have hZero : (fun z ↦ transcript (P z) t h * finiteTV (P z t h) (Y z t h)) =
        fun _ ↦ 0 := by
      funext z
      simp only [P, Y, kernel, weights, dite_eq_left ht, dite_eq_right hl, finiteTV, sub_self,
        abs_zero, Finset.sum_const_zero, zero_div, mul_zero]
    dsimp only
    rw [hZero]
    refine ⟨integrable_const 0, ?_⟩
    rw [integral_zero]
    exact div_nonneg hB (pow_nonneg (Nat.cast_nonneg p) t)

end CheckerboardAdaptiveProtocol

end PEPSProofs.ReadoutBorn
