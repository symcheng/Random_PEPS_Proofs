import PEPSProofs.BornSparseHistoryArithmetic
import PEPSProofs.BornSparseHistoryExpectation
import PEPSProofs.BornTiltEstimate
import PEPSProofs.PrefixRadius
import PEPSProofs.ReadoutSamplingHistory
import PEPSProofs.SequentialLogWeights

/-! Relate the sparse sequential sampler to the actual sharp Born prefix
law and average its error on the original Gaussian sample space. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass transcript)

section OrderedHistory

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Read the labels of an ordered sharp history at its measurement sites. -/
def sharpOrderedLabels {n : ℕ} (e : Fin n ↪ V) (h : Fin n → Fin p) :
    reportedSites e → Fin p :=
  h ∘ (reportedSitesEquiv e).symm

omit [Fintype V] [LinearOrder V] in
@[simp] theorem sharpOrderedLabels_apply {n : ℕ} (e : Fin n ↪ V) (h : Fin n → Fin p)
    (i : Fin n) : sharpOrderedLabels e h (reportedSitesEquiv e i) = h i := by
  simp [sharpOrderedLabels]

omit [Fintype V] in
/-- Pinning the appended site after pinning the prefix gives the same
rows as pinning the entire extended sharp history at once. -/
theorem bornDefectRows_ordered_snoc {n : ℕ} (A : SiteRows G D p)
    (e : Fin (n + 1) ↪ V) (h : Fin n → Fin p) (a : Fin p) :
    let e₀ := Fin.castSuccEmb.trans e
    bornDefectRows A (reportedSites e) (sharpOrderedLabels e (Fin.snoc h a)) =
      bornDefectRows (bornDefectRows A (reportedSites e₀) (sharpOrderedLabels e₀ h))
        {e (Fin.last n)} (fun _ ↦ a) := by
  intro e₀
  funext v s
  by_cases hv : v ∈ reportedSites e
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hmem : e (Fin.last n) ∈ reportedSites e := (reportedSitesEquiv e (Fin.last n)).property
      have hfresh : e (Fin.last n) ∉ reportedSites e₀ := last_not_mem_reportedSites e
      simp only [bornDefectRows, hmem, dite_true, Finset.mem_singleton, dite_eq_right hfresh]
      change A (e (Fin.last n)) (sharpOrderedLabels e (Fin.snoc h a)
        (reportedSitesEquiv e (Fin.last n))) = A (e (Fin.last n)) a
      rw [sharpOrderedLabels_apply, Fin.snoc_last]
    · have hmem : e j.castSucc ∈ reportedSites e := (reportedSitesEquiv e j.castSucc).property
      have hprev : e j.castSucc ∈ reportedSites e₀ := (reportedSitesEquiv e₀ j).property
      have hne : e j.castSucc ≠ e (Fin.last n) := fun he ↦ Fin.castSucc_ne_last j (e.injective he)
      simp only [bornDefectRows, hmem, hprev, dite_true, Finset.mem_singleton, dite_eq_right hne]
      change A (e j.castSucc) (sharpOrderedLabels e (Fin.snoc h a)
        (reportedSitesEquiv e j.castSucc)) = A (e j.castSucc) (sharpOrderedLabels e₀ h (reportedSitesEquiv e₀ j))
      rw [sharpOrderedLabels_apply, sharpOrderedLabels_apply, Fin.snoc_castSucc]
  · have hlast : v ≠ e (Fin.last n) := fun he ↦ hv (he ▸ (reportedSitesEquiv e (Fin.last n)).property)
    have hprev : v ∉ reportedSites e₀ := by
      intro ht
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ht
      exact hv (Finset.mem_map.mpr ⟨j.castSucc, Finset.mem_univ _, hj⟩)
    simp [bornDefectRows, hv, hprev, hlast]

/-- The full-network unnormalized weights for the possible appended labels
sum to `p` times the full weight of the preceding sharp history. -/
theorem sum_sharpOrdered_append_weight {n : ℕ} (A : SiteRows G D p) (hp : p ≠ 0)
    (e : Fin (n + 1) ↪ V) (h : Fin n → Fin p) :
    let e₀ := Fin.castSuccEmb.trans e
    (∑ a : Fin p, partialContraction (bornDefectRows A (reportedSites e)
      (sharpOrderedLabels e (Fin.snoc h a))) Finset.univ) =
        (p : ℝ) * partialContraction (bornDefectRows A (reportedSites e₀)
          (sharpOrderedLabels e₀ h)) Finset.univ := by
  intro e₀
  let v := e (Fin.last n)
  let B := bornDefectRows A (reportedSites e₀) (sharpOrderedLabels e₀ h)
  simp_rw [bornDefectRows_ordered_snoc]
  change (∑ a : Fin p, partialContraction (bornDefectRows B {v} (fun _ ↦ a)) Finset.univ) = _
  let label := Equiv.funUnique (↥({v} : Finset V)) (Fin p)
  rw [← Fintype.sum_equiv label (fun y ↦ partialContraction (bornDefectRows B {v} y) Finset.univ)
      (fun a ↦ partialContraction (bornDefectRows B {v} (fun _ ↦ a)) Finset.univ) ?_]
  · simpa only [Finset.card_singleton, pow_one] using
      sum_bornDefectContraction B hp {v} Finset.univ
  · intro y
    congr 2
    funext i
    exact congrArg y (Subsingleton.elim _ _)

/-- The true probability of an ordered sharp history. -/
def sharpOrderedHistoryMass {n : ℕ} (A : SiteRows G D p)
    (e : Fin n ↪ V) (h : Fin n → Fin p) : ℝ :=
  bornHistoryMass A (reportedSites e) Finset.univ (sharpOrderedLabels e h)

/-- The conditional with exact full contractions appends a true sharp
Born outcome. -/
theorem sharpOrderedHistoryMass_snoc {n : ℕ} (A : SiteRows G D p) (hp : p ≠ 0)
    (e : Fin (n + 1) ↪ V) (h : Fin n → Fin p) (a : Fin p)
    (hpos : ∀ H y, 0 < partialContraction (bornDefectRows A H y) Finset.univ) :
    let e₀ := Fin.castSuccEmb.trans e
    let W := fun b : Fin p ↦ partialContraction (bornDefectRows A (reportedSites e)
      (sharpOrderedLabels e (Fin.snoc h b))) Finset.univ
    sharpOrderedHistoryMass A e (Fin.snoc h a) =
      sharpOrderedHistoryMass A e₀ h * normalizedMass W a := by
  intro e₀ W
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hB := (hpos (reportedSites e₀) (sharpOrderedLabels e₀ h)).ne'
  have hS : (∑ b, W b) = (p : ℝ) *
      partialContraction (bornDefectRows A (reportedSites e₀) (sharpOrderedLabels e₀ h)) Finset.univ :=
    sum_sharpOrdered_append_weight A hp e h
  have hA : partialContraction A Finset.univ ≠ 0 := by
    let y : (∅ : Finset V) → Fin p := fun v ↦ (Finset.notMem_empty v.val v.property).elim
    have he : bornDefectRows A (∅ : Finset V) y = A := by
      funext v s
      simp [bornDefectRows]
    simpa only [he] using (hpos ∅ y).ne'
  simp only [sharpOrderedHistoryMass, bornHistoryMass, bornTiltWeight, normalizedMass, reportedSites_card]
  change W a / partialContraction A Finset.univ / (p : ℝ) ^ (n + 1) =
    partialContraction (bornDefectRows A (reportedSites e₀) (sharpOrderedLabels e₀ h)) Finset.univ /
      partialContraction A Finset.univ / (p : ℝ) ^ n * (W a / (∑ b, W b))
  rw [hS, pow_succ]
  field_simp [hp', hA, hB]

/-- The first `n` sites in the prescribed draw order. -/
def sharpOrderedPrefix {k n : ℕ} (e : Fin k ↪ V) (hn : n ≤ k) : Fin n ↪ V :=
  (Fin.castLEEmb hn).trans e

omit [Fintype V] [LinearOrder V] in
private theorem sharpOrderedPrefix_succ {k n : ℕ} (e : Fin k ↪ V) (hn : n + 1 ≤ k) :
    Fin.castSuccEmb.trans (sharpOrderedPrefix e hn) = sharpOrderedPrefix e (by omega : n ≤ k) := by
  ext i
  rfl

omit [Fintype V] [LinearOrder V] in
/-- Extending the ordered prefix retains all its previous measurement sites. -/
theorem sharpOrderedPrefix_sites_succ {k n : ℕ} (e : Fin k ↪ V) (hn : n + 1 ≤ k) :
    reportedSites (sharpOrderedPrefix e (by omega : n ≤ k)) ⊆
      reportedSites (sharpOrderedPrefix e hn) := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_map.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩

omit [Fintype V] [LinearOrder V] in
/-- On the previous prefix, appending a sharp outcome preserves the labels
used to define the Born tilt. -/
theorem sharpOrderedPrefix_labels_succ {k n : ℕ} (e : Fin k ↪ V) (hn : n + 1 ≤ k)
    (h : Fin n → Fin p) (a : Fin p) (v : reportedSites (sharpOrderedPrefix e (by omega : n ≤ k))) :
    let next := sharpOrderedPrefix e hn
    sharpOrderedLabels next (Fin.snoc h a) ⟨v.val, sharpOrderedPrefix_sites_succ e hn v.property⟩ =
      sharpOrderedLabels (sharpOrderedPrefix e (by omega : n ≤ k)) h v := by
  intro next
  let prev := sharpOrderedPrefix e (by omega : n ≤ k)
  let i := (reportedSitesEquiv prev).symm v
  have hi : reportedSitesEquiv prev i = v := Equiv.apply_symm_apply _ _
  have hNext : reportedSitesEquiv next i.castSucc =
      ⟨v.val, sharpOrderedPrefix_sites_succ e hn v.property⟩ := by
    apply Subtype.ext
    change (reportedSitesEquiv prev i).val = v.val
    exact congrArg Subtype.val hi
  rw [← hNext, sharpOrderedLabels_apply, Fin.snoc_castSucc]
  rfl

/-- The true full-contraction weights for each next outcome. -/
def sharpOrderedWeight {k : ℕ} (A : SiteRows G D p) (e : Fin k ↪ V)
    (n : ℕ) (h : Fin n → Fin p) (a : Fin p) : ℝ :=
  if hn : n < k then
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
    partialContraction (bornDefectRows A (reportedSites next) (sharpOrderedLabels next (Fin.snoc h a)))
      Finset.univ
  else 1

private theorem sharpOrderedWeight_pos {k : ℕ} (A : SiteRows G D p) (e : Fin k ↪ V)
    (hpos : ∀ H y, 0 < partialContraction (bornDefectRows A H y) Finset.univ)
    (n : ℕ) (h : Fin n → Fin p) (a : Fin p) :
    0 < sharpOrderedWeight A e n h a := by
  unfold sharpOrderedWeight
  split
  · exact hpos _ _
  · exact zero_lt_one

/-- The transcript from the exact conditional weights is the TNLean sharp
Born marginal, written in the prescribed draw order. -/
theorem transcript_sharpOrderedWeight {k n : ℕ} (A : SiteRows G D p) (hp : p ≠ 0)
    (e : Fin k ↪ V) (hn : n ≤ k) (h : Fin n → Fin p)
    (hpos : ∀ H y, 0 < partialContraction (bornDefectRows A H y) Finset.univ) :
    transcript (fun i g ↦ normalizedMass (sharpOrderedWeight A e i g)) n h =
      sharpOrderedHistoryMass A (sharpOrderedPrefix e hn) h := by
  induction n with
  | zero =>
    have hEmpty : reportedSites (sharpOrderedPrefix e hn) = ∅ :=
      Finset.card_eq_zero.mp (reportedSites_card _)
    have he : bornDefectRows A (reportedSites (sharpOrderedPrefix e hn))
        (sharpOrderedLabels (sharpOrderedPrefix e hn) h) = A := by
      funext v s
      have hv : v ∉ reportedSites (sharpOrderedPrefix e hn) := by simp [hEmpty]
      simp only [bornDefectRows, dite_eq_right hv]
    have hA : partialContraction A Finset.univ ≠ 0 := by
      simpa only [he] using (hpos _ (sharpOrderedLabels (sharpOrderedPrefix e hn) h)).ne'
    simp only [transcript, sharpOrderedHistoryMass, bornHistoryMass, bornTiltWeight, he,
      reportedSites_card, pow_zero, div_one, div_self hA]
  | succ n ih =>
    have hlt : n < k := by omega
    have hs (g : Fin n → Fin p) (a : Fin p) :
        transcript (fun i g ↦ normalizedMass (sharpOrderedWeight A e i g)) (n + 1) (Fin.snoc g a) =
          sharpOrderedHistoryMass A (sharpOrderedPrefix e hn) (Fin.snoc g a) := by
      rw [SequentialSampling.transcript_snoc, ih (by omega : n ≤ k) g]
      have hW : sharpOrderedWeight A e n g = fun b ↦ partialContraction
          (bornDefectRows A (reportedSites (sharpOrderedPrefix e hn))
            (sharpOrderedLabels (sharpOrderedPrefix e hn) (Fin.snoc g b))) Finset.univ := by
        funext b
        rw [sharpOrderedWeight, dite_eq_left hlt]
      rw [hW]
      simpa only [sharpOrderedPrefix_succ] using
        (sharpOrderedHistoryMass_snoc A hp (sharpOrderedPrefix e hn) g a hpos).symm
    simpa only [Fin.snoc_init_self] using hs (Fin.init h) (h (Fin.last n))

end OrderedHistory

section TiltAveraging

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The normalized one-history tilt accounts for the true prefix mass,
with its label-count factor. -/
theorem sharpOrderedHistoryMass_integral_mul {n : ℕ} (e : Fin n ↪ V)
    (h : Fin n → Fin p) (f : gaussianGraphSamples G D p → ℝ)
    (hf : Integrable f (gaussianGraphBornTilt (reportedSites e) (sharpOrderedLabels e h))) :
    let μ := gaussianGraphLaw G D p
    let ν := gaussianGraphBornTilt (reportedSites e) (sharpOrderedLabels e h)
    let M := fun z ↦ sharpOrderedHistoryMass (gaussianGraphRows z) e h * f z
    Integrable M μ ∧ (∫ z, M z ∂μ) = (∫ z, f z ∂ν) / (p : ℝ) ^ n := by
  intro μ ν M
  let W := fun z : gaussianGraphSamples G D p ↦
    bornTiltWeight (gaussianGraphRows z) (reportedSites e) Finset.univ (sharpOrderedLabels e h)
  have hW (z : gaussianGraphSamples G D p) : 0 ≤ W z := bornTiltWeight_nonneg _ _ _ _
  have hm : Measurable (fun z ↦ ENNReal.ofReal (W z)) :=
    (measurable_gaussianGraph_bornTiltWeight (reportedSites e) Finset.univ (sharpOrderedLabels e h)).ennreal_ofReal
  have hFinite : ∀ᵐ z ∂μ, ENNReal.ofReal (W z) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hInt : Integrable (fun z ↦ W z * f z) μ := by
    have h := (integrable_withDensity_iff_integrable_smul' hm hFinite).mp hf
    simpa only [ENNReal.toReal_ofReal (hW _), smul_eq_mul] using h
  have hMean : (∫ z, f z ∂ν) = ∫ z, W z * f z ∂μ := by
    change (∫ z, f z ∂μ.withDensity fun z ↦ ENNReal.ofReal (W z)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm hFinite]
    simp only [ENNReal.toReal_ofReal (hW _), smul_eq_mul]
  have he : M = fun z ↦ (W z * f z) / (p : ℝ) ^ n := by
    funext z
    simp only [M, sharpOrderedHistoryMass, bornHistoryMass, W, reportedSites_card, div_mul_eq_mul_div]
  rw [he, integral_div, ← hMean]
  exact ⟨hInt.div_const _, rfl⟩

end TiltAveraging

section SparseSampler

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

/-- The approximate sparse weights use exactly the guarded-ball sharp
normalizer estimates, including the exact branch at the half-side cutoff. -/
def sharpSparseOrderedWeight {k : ℕ} (A : SquareTorusRows L D p) (e : Fin k ↪ TorusVertex L L)
    (r n : ℕ) (h : Fin n → Fin p) (a : Fin p) : ℝ :=
  if hn : n < k then
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
    bornSharpSparseOrderedEstimate A (reportedSites next) (sharpOrderedLabels next (Fin.snoc h a)) r
  else 1

private theorem sharpSparseOrderedWeight_pos {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r : ℕ)
    (hpos : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U)
    (n : ℕ) (h : Fin n → Fin p) (a : Fin p) :
    0 < sharpSparseOrderedWeight A e r n h a := by
  unfold sharpSparseOrderedWeight
  split
  · exact bornSharpSparseOrderedEstimate_pos A _ _ _ (hpos _ _)
  · exact zero_lt_one

/-- The cross-ratio decay input in the paper, under the previous sharp
history tilt and for the graph with the next proposed outcome pinned. -/
def sharpSparseCrossRatioDecay {k : ℕ} (e : Fin k ↪ TorusVertex L L) (D p : ℕ) (C θ : ℝ) : Prop :=
  ∀ (n : ℕ) (hn : n < k) (h : Fin n → Fin p) (a : Fin p),
    let prev := sharpOrderedPrefix e hn.le
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
    let H := reportedSites prev
    let K := reportedSites next
    let ν := gaussianGraphBornTilt (G := torusGraph L L) (D := D) H (sharpOrderedLabels prev h)
    ∀ U : Finset (TorusVertex L L), K ⊆ U →
    ∀ v w : TorusVertex L L, v ≠ w → v ∉ U → w ∉ U →
      let Q := bornDefectCrossRatio (G := torusGraph L L) (D := D) K
        (sharpOrderedLabels next (Fin.snoc h a)) U v w
      Integrable (fun z ↦ |Real.log (Q z)|) ν ∧
        (∫ z, |Real.log (Q z)| ∂ν) ≤ C * θ ^ (torusGraph L L).dist v w

/-- The expected log error for each candidate weight, multiplied by the
true probability of the preceding record, on the original Gaussian law. -/
theorem sharpSparseOrderedWeight_log_integral_le {k n : ℕ} (e : Fin k ↪ TorusVertex L L)
    (hn : n < k) (h : Fin n → Fin p) (a : Fin p) (r : ℕ)
    (hD : D ≠ 0) (hp : p ≠ 0) {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hDecay : sharpSparseCrossRatioDecay e D p C θ) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let prev := sharpOrderedPrefix e hn.le
    let M (z : gaussianGraphSamples G D p) :=
      let A := gaussianGraphRows z
      sharpOrderedHistoryMass A prev h *
        |Real.log (sharpSparseOrderedWeight A e r n h a) - Real.log (sharpOrderedWeight A e n h a)|
    Integrable M μ ∧
      (∫ z, M z ∂μ) ≤ (((L * L : ℕ) : ℝ) ^ 2 * (C * θ ^ (r + 1))) / (p : ℝ) ^ n := by
  intro G μ prev M
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let H := reportedSites prev
  let K := reportedSites next
  let y := sharpOrderedLabels prev h
  let b := sharpOrderedLabels next (Fin.snoc h a)
  let ν := gaussianGraphBornTilt (G := G) (D := D) H y
  let F (z : gaussianGraphSamples G D p) :=
    |Real.log (bornSharpSparseOrderedEstimate (gaussianGraphRows z) K b r) -
      Real.log (partialContraction (bornDefectRows (gaussianGraphRows z) K b) Finset.univ)|
  have hν : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hPos := hν.ae_le (gaussianGraph_bornDefect_ae_pos (G := G) hD hp K b)
  obtain ⟨hInt, hMean⟩ := bornSharpSparseOrderedEstimate_log_integral_le hD ν K b r hPos hC hθ hθ₁
    (by
      intro i hi j hj
      obtain ⟨hne, hv, hw, hK, _⟩ := bornSparseOmittedPrefix_holes K i j r hi hj
      exact hDecay n hn h a (bornSparseOmittedPrefix K i r j) hK _ _ hne hv hw)
  have hM : M = fun z ↦ sharpOrderedHistoryMass (gaussianGraphRows z) prev h * F z := by
    funext z
    simp only [M, F, sharpOrderedWeight, sharpSparseOrderedWeight, dite_eq_left hn, K, b, next]
  rw [hM]
  obtain ⟨hIntM, hEq⟩ := sharpOrderedHistoryMass_integral_mul prev h F hInt
  refine ⟨hIntM, ?_⟩
  rw [hEq]
  exact div_le_div_of_nonneg_right hMean (by positivity)

/-- A positive family of approximate prefix weights samples the true Born
marginal within the requested error when its true-history log errors fit
the aggregate budget. The approximator may restore arbitrary measured sites. -/
theorem sharpOrderedSampling_bad_measure_le_of_logErrors {k : ℕ}
    (e : Fin k ↪ TorusVertex L L) (hD : D ≠ 0) (hp : p ≠ 0)
    (W' : SquareTorusRows L D p → ∀ n : ℕ, (Fin n → Fin p) → Fin p → ℝ)
    (scale : ℝ) (hScale : 0 < scale)
    {B ε η : ℝ} (hε : 0 < ε) (hBudget : 2 * (k : ℝ) * (p : ℝ) * B ≤ ε * η) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let P (z : gaussianGraphSamples G D p) := sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples G D p) :=
      transcript (fun i h ↦ normalizedMass (W' (gaussianGraphRows z) i h)) k
    (∀ᵐ z ∂μ, ∀ (i : ℕ) (h : Fin i → Fin p) (a : Fin p), 0 < W' (gaussianGraphRows z) i h a) →
    (∀ (i : Fin k) (h : Fin i.val → Fin p) (a : Fin p),
      let E (z : gaussianGraphSamples G D p) :=
        let A := gaussianGraphRows z
        sharpOrderedHistoryMass A (sharpOrderedPrefix e i.isLt.le) h *
          |Real.log (W' A i h a) - Real.log (scale * sharpOrderedWeight A e i h a)|
      Integrable E μ ∧ (∫ z, E z ∂μ) ≤ B / (p : ℝ) ^ i.val) →
    μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η := by
  intro G μ P Q hWeight hMoment
  let _ : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
  let E (i : Fin k) (h : Fin i.val → Fin p) (a : Fin p) (z : gaussianGraphSamples G D p) :=
    let A := gaussianGraphRows z
    sharpOrderedHistoryMass A (sharpOrderedPrefix e i.isLt.le) h *
      |Real.log (W' A i h a) - Real.log (scale * sharpOrderedWeight A e i h a)|
  let F (z : gaussianGraphSamples G D p) :=
    ∑ i : Fin k, ∑ h : Fin i.val → Fin p, ∑ a : Fin p, 2 * E i h a z
  have hE (i : Fin k) (h : Fin i.val → Fin p) (a : Fin p) :
      Integrable (E i h a) μ ∧ (∫ z, E i h a z ∂μ) ≤ B / (p : ℝ) ^ i.val :=
    hMoment i h a
  have hInner (i : Fin k) (h : Fin i.val → Fin p) :
      Integrable (fun z ↦ ∑ a : Fin p, 2 * E i h a z) μ :=
    integrable_finsetSum _ fun a _ ↦ ((hE i h a).1.const_mul 2)
  have hMiddle (i : Fin k) :
      Integrable (fun z ↦ ∑ h : Fin i.val → Fin p, ∑ a : Fin p, 2 * E i h a z) μ :=
    integrable_finsetSum _ fun h _ ↦ hInner i h
  have hF : Integrable F μ := integrable_finsetSum _ fun i _ ↦ hMiddle i
  have hF₀ : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun z ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (by norm_num) (mul_nonneg (bornHistoryMass_nonneg _ _ _ _) (abs_nonneg _))
  have hMean : (∫ z, F z ∂μ) ≤ ε * η := by
    change (∫ z, ∑ i : Fin k, ∑ h : Fin i.val → Fin p, ∑ a : Fin p, 2 * E i h a z ∂μ) ≤ _
    rw [integral_finsetSum _ (fun i _ ↦ hMiddle i)]
    refine le_trans (b := ∑ i : Fin k, ∑ _h : Fin i.val → Fin p,
      ∑ _a : Fin p, 2 * (B / (p : ℝ) ^ i.val)) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · rw [integral_finsetSum _ (fun h _ ↦ hInner i h)]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [integral_finsetSum _ (fun a _ ↦ (hE i h a).1.const_mul 2)]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hE i h a).2 (by norm_num)
    · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
      have hStep (i : Fin k) :
          (∑ _h : Fin i.val → Fin p, ∑ _a : Fin p, 2 * (B / (p : ℝ) ^ i.val)) = 2 * (p : ℝ) * B := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Nat.cast_pow]
        field_simp [hp']
      simp_rw [hStep]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (k : ℝ) * (2 * (p : ℝ) * B) = 2 * (k : ℝ) * (p : ℝ) * B by ring]
      exact hBudget
  have hAll : ∀ᵐ z ∂μ, ∀ H y U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    apply ae_all_iff.mpr
    intro H
    exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hD hp H y
  have hPoint : ∀ᵐ z ∂μ, finiteTV (P z) (Q z) ≤ F z := by
    filter_upwards [hAll, hWeight] with z hz hWz
    let A := gaussianGraphRows z
    let W (n : ℕ) (h : Fin n → Fin p) (a : Fin p) := scale * sharpOrderedWeight A e n h a
    let WApprox := W' A
    have hScaleEq : (fun n h ↦ normalizedMass (W n h)) =
        fun n h ↦ normalizedMass (sharpOrderedWeight A e n h) := by
      funext n h a
      simp only [W, normalizedMass, ← Finset.mul_sum]
      exact mul_div_mul_left _ _ hScale.ne'
    have hPw : transcript (fun i h ↦ normalizedMass (W i h)) k = P z := by
      funext h
      have hrefl : sharpOrderedPrefix e (le_refl k) = e := by
        apply Function.Embedding.ext
        intro i
        rfl
      rw [hScaleEq]
      simpa only [P, A, hrefl] using
        transcript_sharpOrderedWeight A hp e (le_refl k) h (fun H y ↦ hz H y Finset.univ)
    have hh := SequentialSampling.finiteTV_normalizedMass_transcript_le W WApprox
      (fun n h a ↦ mul_pos hScale (sharpOrderedWeight_pos A e (fun H y ↦ hz H y Finset.univ) n h a))
      hWz k
    dsimp only at hh
    rw [hPw] at hh
    refine hh.trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hScaleEq]
    rw [transcript_sharpOrderedWeight A hp e i.isLt.le h (fun H y ↦ hz H y Finset.univ)]
    simp only [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [E, W, WApprox, A]
      ring
  have hMarkov := (mul_meas_ge_le_integral_of_nonneg hF₀ hF ε).trans hMean
  refine (le_trans (b := μ.real {z | ε ≤ F z}) ?_ (le_of_mul_le_mul_left hMarkov hε))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hPoint] with z hz hbad
  exact (hbad.trans_le hz).le

/-- Under the original Gaussian draw, a radius with sufficient expected
log-error budget gives the stated probability guarantee for the sparse
sampler and the actual sharp Born marginal. -/
theorem sharpSparseSampling_bad_measure_le {k r : ℕ} (e : Fin k ↪ TorusVertex L L)
    (hD : D ≠ 0) (hp : p ≠ 0) {C θ ε η : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε : 0 < ε) (hDecay : sharpSparseCrossRatioDecay e D p C θ)
    (hBudget : 2 * (k : ℝ) * (p : ℝ) * (((L * L : ℕ) : ℝ) ^ 2 * (C * θ ^ (r + 1))) ≤ ε * η) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let P (z : gaussianGraphSamples G D p) := sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples G D p) :=
      transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e r i h)) k
    μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η := by
  intro G μ P Q
  refine sharpOrderedSampling_bad_measure_le_of_logErrors e hD hp
    (fun A ↦ sharpSparseOrderedWeight A e r) 1 zero_lt_one hε hBudget ?_ ?_
  · have hAll : ∀ᵐ z ∂μ, ∀ H y U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
      apply ae_all_iff.mpr
      intro H
      exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hD hp H y
    filter_upwards [hAll] with z hz
    exact sharpSparseOrderedWeight_pos (gaussianGraphRows z) e r hz
  · intro i h a
    simpa only [one_mul] using sharpSparseOrderedWeight_log_integral_le e i.isLt h a r hD hp hC hθ hθ₁ hDecay

/-- Use the existing positive logarithmic radius with the number of
history queries times the ordered site-pair count. -/
def sharpSparseSamplingRadius (L p k : ℕ) (C θ ε η : ℝ) : ℕ :=
  prefixRadius (k * p * (L * L) ^ 2) C (-Real.log θ) ε η

theorem sharpSparseSamplingRadius_budget (L p k : ℕ) {C θ ε η : ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1) (hε : 0 < ε) (hη : 0 < η) :
    let r := sharpSparseSamplingRadius L p k C θ ε η
    2 * (k : ℝ) * (p : ℝ) * (((L * L : ℕ) : ℝ) ^ 2 * (C * θ ^ (r + 1))) ≤ ε * η := by
  intro r
  let N := k * p * (L * L) ^ 2
  let β := -Real.log θ
  let cβ := 4 + 8 / (Real.exp 1 * β)
  let u := ((N : ℝ) * C * cβ) / (η * Real.log (1 + ε))
  let T := 2 * (N : ℝ) * C
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hEq : 2 * (k : ℝ) * (p : ℝ) * (((L * L : ℕ) : ℝ) ^ 2 * (C * θ ^ (r + 1))) =
      T * θ ^ (r + 1) := by
    simp only [T, N, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hEq]
  by_cases hsmall : T ≤ ε * η
  · exact (mul_le_of_le_one_right hT (pow_le_one₀ hθ.le hθ₁.le)).trans hsmall
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hθ hθ₁)
  have hcβ : 2 ≤ cβ := by
    have h : 0 ≤ 8 / (Real.exp 1 * β) := by positivity
    dsimp only [cβ]
    linarith only [h]
  have hlogε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith only [hε])
  have hlogε₁ : Real.log (1 + ε) ≤ ε := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by positivity)
    linarith only [h]
  let y := T / (ε * η)
  have hy : 1 < y :=
    (lt_div_iff₀ (mul_pos hε hη)).2 (by simpa only [one_mul] using lt_of_not_ge hsmall)
  have hy₀ : 0 < y := zero_lt_one.trans hy
  have hyu : y ≤ u := by
    calc
      y = ((N : ℝ) * C * 2) / (η * ε) := by
        simp only [y, T, mul_comm η ε]
        ring
      _ ≤ ((N : ℝ) * C * cβ) / (η * ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcβ (by positivity)) (by positivity)
      _ ≤ u := by
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hη hlogε)
          (mul_le_mul_of_nonneg_left hlogε₁ hη.le)
  have hr : 2 / β * Real.log u ≤ (r : ℝ) :=
    prefixRadius_ge_threshold N C β ε η
  have hMul : 2 * Real.log u ≤ β * (r : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hr hβ.le
    rwa [show β * (2 / β * Real.log u) = 2 * Real.log u by field_simp] at hh
  have hlogs := Real.log_le_log hy₀ hyu
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (hy.le.trans hyu)
  have hExp : -(β * ((r + 1 : ℕ) : ℝ)) ≤ -Real.log y := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hMul, hlogs, hlogu, hβ.le]
  have hθr : θ ^ (r + 1) ≤ y⁻¹ := by
    have h := Real.exp_le_exp.mpr hExp
    rw [show -(β * ((r + 1 : ℕ) : ℝ)) = Real.log θ * ((r + 1 : ℕ) : ℝ) by simp [β],
      Real.exp_mul, Real.exp_log hθ, Real.rpow_natCast, Real.exp_neg, Real.exp_log hy₀] at h
    exact h
  have hT₀ : T ≠ 0 := (mul_pos hε hη).trans (lt_of_not_ge hsmall) |>.ne'
  calc
    T * θ ^ (r + 1) ≤ T * y⁻¹ := mul_le_mul_of_nonneg_left hθr hT
    _ = ε * η := by simp only [y, inv_div]; field_simp

/-- The original Gaussian success guarantee at the chosen logarithmic
radius, with the exact sharp conditional kernels. -/
theorem sharpSparseSampling_radius_bad_measure_le {k : ℕ} (e : Fin k ↪ TorusVertex L L)
    (hD : D ≠ 0) (hp : p ≠ 0) {C θ ε η : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hε : 0 < ε) (hη : 0 < η) (hDecay : sharpSparseCrossRatioDecay e D p C θ) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let r := sharpSparseSamplingRadius L p k C θ ε η
    let P (z : gaussianGraphSamples G D p) := sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples G D p) :=
      transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e r i h)) k
    μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η :=
  sharpSparseSampling_bad_measure_le e hD hp hC.le hθ.le hθ₁.le hε hDecay
    (sharpSparseSamplingRadius_budget L p k hC hθ hθ₁ hε hη)

omit [Fact (1 < L)] in
/-- Absorb the ordered site-pair count into a factor two in the logarithmic
radius, preserving the manuscript's dependence on the number of sites. -/
theorem sharpSparseSamplingRadius_le_log {k : ℕ} (hk : 0 < k) (hp : 0 < p)
    {C θ ε η : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let β := -Real.log θ
    (sharpSparseSamplingRadius L p k C θ ε η : ℝ) ≤
      1 + 4 / β * Real.log (prefixRadiusFactor C β * ((k * p * (L * L) : ℕ) : ℝ) / (ε * η)) := by
  intro β
  let N := L * L
  let F := prefixRadiusFactor C β
  let A := F * ((k * p : ℕ) : ℝ) / (ε * η)
  let Z := F * ((k * p * N : ℕ) : ℝ) / (ε * η)
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hθ hθ₁)
  have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hK : 0 < k * p := Nat.mul_pos hk hp
  have hF : 1 ≤ F := le_max_left _ _
  have hA : 1 ≤ A := by
    apply (le_div_iff₀ (mul_pos hε hη)).2
    rw [one_mul]
    have hprod : ε * η ≤ 1 := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hε₁ hη.le).trans
        (show (1 : ℝ) * η ≤ 1 by simpa only [one_mul] using hη₁)
    exact hprod.trans (one_le_mul_of_one_le_of_one_le hF (by exact_mod_cast hK))
  have hZ : Z = A * (N : ℝ) := by
    simp only [Z, A, Nat.cast_mul]
    ring
  have harg :
      F * ((k * p * N ^ 2 : ℕ) : ℝ) / (ε * η) ≤ Z ^ 2 := by
    have h : F * ((k * p * N ^ 2 : ℕ) : ℝ) / (ε * η) = A * (N : ℝ) ^ 2 := by
      simp only [A, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [h, hZ, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hA (zero_le_one.trans hA)
  have hLog := Real.log_le_log (by positivity : 0 < F * ((k * p * N ^ 2 : ℕ) : ℝ) / (ε * η)) harg
  have hpref := prefixRadius_le_log_bound (Nat.mul_pos hK (pow_pos hN 2)) hC hβ hε hε₁ hη hη₁
  calc
    _ ≤ 1 + 2 / β * Real.log (F * ((k * p * N ^ 2 : ℕ) : ℝ) / (ε * η)) := hpref
    _ ≤ 1 + 2 / β * Real.log (Z ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2 / β by positivity)
      linarith only [h]
    _ = _ := by
      rw [Real.log_pow]
      change 1 + 2 / β * (2 * Real.log Z) = 1 + 4 / β * Real.log Z
      ring

variable [Fact (2 < L)]

/-- The counted sharp conditional returns precisely the probabilities
used by the approximate transcript. -/
theorem run_sharpSparseOrderedConditional {k : ℕ} (A : SquareTorusRows L D p)
    (hD : D ≠ 0) (e : Fin k ↪ TorusVertex L L) (i : Fin k) (h : Fin i.val → Fin p) (r : ℕ)
    {σ : ℕ} (hσ : 2 ≤ σ)
    (hsep : ∀ j j' : Fin k, j ≠ j' → σ ≤ (torusGraph L L).dist (e j) (e j'))
    (hpos : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U) :
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt i.isLt)
    let H := reportedSites next
    let labels := fun a : Fin p ↦ sharpOrderedLabels next (Fin.snoc h a)
    (bornSharpConditionalArithmetic A H labels r).run =
      (Vector.ofFn (normalizedMass (sharpSparseOrderedWeight A e r i h)),
        Multiplicative.ofAdd (p * (bornSharpSparseOrderedCount H D p r + 2))) := by
  intro next H labels
  have hS : ∀ v ∈ H, ∀ w ∈ H, v ≠ w → σ ≤ (torusGraph L L).dist v w := by
    intro v hv w hw hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hw
    exact hsep _ _ (fun he ↦ hne (congrArg e he))
  have hW : sharpSparseOrderedWeight A e r i h = fun a ↦ bornSharpSparseOrderedEstimate A H (labels a) r := by
    funext a
    rw [sharpSparseOrderedWeight, dite_eq_left i.isLt]
  rw [run_bornSharpConditionalArithmetic A hD H labels r hσ hS (fun a U ↦ (hpos H (labels a) U).ne'), hW]
  rfl

end SparseSampler

end PEPSProofs.ReadoutBorn
