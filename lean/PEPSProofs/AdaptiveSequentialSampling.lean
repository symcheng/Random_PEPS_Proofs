import PEPSProofs.BornSparseSamplingProbability

/-! Finite transcript coupling for protocols with early stopping. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.SequentialSampling

variable {α γ Ω : Type*}

section Postprocess

variable [Fintype α] [Fintype γ] [DecidableEq γ]

/-- The mass of a record after deterministic postprocessing. -/
def recordMass (f : α → γ) (P : α → ℝ) (a : γ) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h ↦ f h = a), P h

/-- Dropping dummy outcomes after a stop cannot increase total variation. -/
theorem finiteTV_recordMass_le (f : α → γ) (P Q : α → ℝ) :
    finiteTV (recordMass f P) (recordMass f Q) ≤ finiteTV P Q := by
  unfold finiteTV
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [recordMass, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, ∑ h ∈ Finset.univ.filter (fun h ↦ f h = a), |P h - Q h| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise Finset.univ f _

end Postprocess

/-- The mass of a given outcome history only depends on the kernels
evaluated along that history. -/
theorem transcript_congr_along_history {n : ℕ}
    (P Q : ∀ t : ℕ, (Fin t → α) → α → ℝ) (h : Fin n → α)
    (hStep : ∀ i : Fin n, let h' : Fin i.val → α := fun j ↦ h (j.castLE (by omega))
      P i h' (h i) = Q i h' (h i)) :
    transcript P n h = transcript Q n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [transcript]
    have hPrefix := ih (Fin.init h) (fun i ↦ hStep i.castSucc)
    have hLast := hStep (Fin.last n)
    exact congrArg₂ (· * ·) hPrefix hLast

/-- Keep the outcomes up to the first prescribed stop or the depth limit. -/
def stoppedRecord {n : ℕ} (stop : ∀ t : ℕ, (Fin t → α) → Bool) (h : Fin n → α) :
    Σ t : Fin (n + 1), Fin t.val → α :=
  let outcomePrefix (t : Fin (n + 1)) (i : Fin t.val) := h (i.castLE (by omega))
  let reached := Finset.univ.filter fun t : Fin (n + 1) ↦ t = Fin.last n ∨ stop t (outcomePrefix t) = true
  let t := reached.min' ⟨Fin.last n, by simp [reached]⟩
  ⟨t, outcomePrefix t⟩

theorem stoppedRecord_stops_or_at_limit {n : ℕ}
    (stop : ∀ t : ℕ, (Fin t → α) → Bool) (h : Fin n → α) :
    (stoppedRecord stop h).1 = Fin.last n ∨
      stop (stoppedRecord stop h).1 (stoppedRecord stop h).2 = true := by
  let pre (t : Fin (n + 1)) (i : Fin t.val) := h (i.castLE (by omega))
  let T := Finset.univ.filter fun t : Fin (n + 1) ↦ t = Fin.last n ∨ stop t (pre t) = true
  have hT : T.Nonempty := ⟨Fin.last n, by simp [T]⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).2

theorem stoppedRecord_depth_le_of_stop {n : ℕ}
    (stop : ∀ t : ℕ, (Fin t → α) → Bool) (h : Fin n → α) (t : Fin (n + 1))
    (ht : stop t (fun i ↦ h (i.castLE (by omega))) = true) : (stoppedRecord stop h).1 ≤ t := by
  let pre (j : Fin (n + 1)) (i : Fin j.val) := h (i.castLE (by omega))
  let T := Finset.univ.filter fun j : Fin (n + 1) ↦ j = Fin.last n ∨ stop j (pre j) = true
  have ht' : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ht⟩
  exact Finset.min'_le T t ht'

section TrueHistory

variable [MeasurableSpace Ω] {p : ℕ} [NeZero p]

/-- Equal fixed-label expectations and an average bound give the
per-label bound in a frozen experiment. -/
theorem frozenHistory_integral_le_of_label_symmetry {n : ℕ} (μ : Measure Ω)
    (F : (Fin n → Fin p) → Ω → ℝ) (hF : ∀ h, Integrable (F h) μ)
    (hSym : ∀ h h', (∫ z, F h z ∂μ) = ∫ z, F h' z ∂μ)
    {B : ℝ} (hB : (∫ z, ∑ h, F h z ∂μ) ≤ B) (h : Fin n → Fin p) :
    (∫ z, F h z ∂μ) ≤ B / (p : ℝ) ^ n := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  apply (le_div_iff₀ (pow_pos hp n)).mpr
  rw [integral_finsetSum _ (fun a _ ↦ hF a)] at hB
  have hSame (h' : Fin n → Fin p) : (∫ z, F h' z ∂μ) = (∫ z, F h z ∂μ) := hSym h' h
  simp_rw [hSame] at hB
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_comm] using hB

/-- A per-label expected error divided by the number of possible
histories controls the stopped transcript on the original input law. -/
theorem adaptiveTranscript_bad_measure_le {n : ℕ} [Fintype γ] [DecidableEq γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P Q : Ω → ∀ t : ℕ, (Fin t → Fin p) → Fin p → ℝ)
    (f : (Fin n → Fin p) → γ)
    (hK : ∀ᵐ z ∂μ, (∀ t h a, 0 ≤ P z t h a) ∧
      (∀ t h a, 0 ≤ Q z t h a) ∧ (∀ t h, ∑ a, Q z t h a = 1))
    {B ε η : ℝ} (hε : 0 < ε) (hBudget : (n : ℝ) * B ≤ ε * η)
    (hStep : ∀ t < n, ∀ h : Fin t → Fin p,
      let E (z : Ω) := transcript (P z) t h * finiteTV (P z t h) (Q z t h)
      Integrable E μ ∧ (∫ z, E z ∂μ) ≤ B / (p : ℝ) ^ t) :
    μ.real {z | ε < finiteTV (recordMass f (transcript (P z) n))
      (recordMass f (transcript (Q z) n))} ≤ η := by
  let E (t : ℕ) (h : Fin t → Fin p) (z : Ω) :=
    transcript (P z) t h * finiteTV (P z t h) (Q z t h)
  let F (z : Ω) := ∑ t ∈ Finset.range n, ∑ h, E t h z
  have hLocal (t : ℕ) (ht : t ∈ Finset.range n) : Integrable (fun z ↦ ∑ h, E t h z) μ :=
    integrable_finsetSum _ fun h _ ↦ (hStep t (Finset.mem_range.mp ht) h).1
  have hF : Integrable F μ := integrable_finsetSum _ hLocal
  have hF₀ : 0 ≤ᵐ[μ] F := by
    filter_upwards [hK] with z hz
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (transcript_nonneg (P z) hz.1 t h) ?_
    unfold finiteTV
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hMean : (∫ z, F z ∂μ) ≤ ε * η := by
    unfold F
    rw [integral_finsetSum _ hLocal]
    refine le_trans (b := ∑ _t ∈ Finset.range n, B) (Finset.sum_le_sum fun t ht ↦ ?_) ?_
    · rw [integral_finsetSum _ (fun h _ ↦ (hStep t (Finset.mem_range.mp ht) h).1)]
      refine (Finset.sum_le_sum fun h _ ↦ (hStep t (Finset.mem_range.mp ht) h).2).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      field_simp
    · simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hBudget
  have hPoint : ∀ᵐ z ∂μ, finiteTV (recordMass f (transcript (P z) n))
      (recordMass f (transcript (Q z) n)) ≤ F z := by
    filter_upwards [hK] with z hz
    exact (finiteTV_recordMass_le f _ _).trans
      (finiteTV_transcript_le (P z) (Q z) hz.1 hz.2.1 hz.2.2 n)
  have hMarkov := (mul_meas_ge_le_integral_of_nonneg hF₀ hF ε).trans hMean
  refine (le_trans (b := μ.real {z | ε ≤ F z}) ?_ (le_of_mul_le_mul_left hMarkov hε))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hPoint] with z hz hBad
  exact (hBad.trans_le hz).le

end TrueHistory

end PEPSProofs.SequentialSampling
