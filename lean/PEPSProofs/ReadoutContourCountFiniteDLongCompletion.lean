import PEPSProofs.ReadoutContourCountFiniteDLongAutomaton
import PEPSProofs.ReadoutContourCountFiniteDPolygonSeries

/-! Restricting an accepted contour word to an initial segment preserves
acceptance. This lets a separate endpoint calculation pay for its suffix. -/

namespace PEPSProofs.ReadoutBorn.ContourMemoryAutomaton

open scoped BigOperators

variable {State : Type*} (A : ContourMemoryAutomaton State)

private theorem mem_accepted_cons_iff {s : State} {k : ℕ} {a : Fin 3} {word : List (Fin 3)} :
    a :: word ∈ A.accepted s (k + 1) ↔ ∃ t, A.next s a = some t ∧ word ∈ A.accepted t k := by
  rw [accepted]
  constructor
  · intro h
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h
    cases ht : A.next s b with
    | none => simp [ht] at hb
    | some t =>
      rw [ht, Option.elim_some] at hb
      obtain ⟨word', hw, he⟩ := Finset.mem_image.mp hb
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact ⟨t, ht, hw⟩
  · rintro ⟨t, ht, hw⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [ht, Option.elim_some]
    exact Finset.mem_image_of_mem _ hw

theorem accepted_prefix {s : State} (pre post : List (Fin 3))
    (h : pre ++ post ∈ A.accepted s (pre.length + post.length)) : pre ∈ A.accepted s pre.length := by
  induction pre generalizing s with
  | nil => simp [accepted]
  | cons a pre ih =>
    change a :: (pre ++ post) ∈ A.accepted s (pre.length + 1 + post.length) at h
    rw [show pre.length + 1 + post.length = pre.length + post.length + 1 by omega] at h
    obtain ⟨t, ht, hWord⟩ := (A.mem_accepted_cons_iff).mp h
    exact (A.mem_accepted_cons_iff).mpr ⟨t, ht, ih hWord⟩

private theorem polygonWords_card_le_with_accepted_prefix (k : ℕ) :
    (@Finset.filter (Fin (k + 8) → Fin 3) isPolygon (Classical.decPred _) Finset.univ).card ≤
      234 * (A.accepted A.start k).card := by
  classical
  let Front := Fin k → Fin 3
  let Back := Fin 8 → Fin 3
  let cut (w : Fin (k + 8) → Fin 3) : Σ _ : Front, Back :=
    ⟨fun i ↦ w (i.castAdd 8), fun i ↦ w (i.natAdd k)⟩
  have hAppend (w : Fin (k + 8) → Fin 3) : Fin.append (cut w).1 (cut w).2 = w := Fin.append_castAdd_natAdd
  have hi : Function.Injective cut := fun a b he ↦
    (hAppend a).symm.trans ((congrArg (fun pair : Σ _ : Front, Back ↦ Fin.append pair.1 pair.2) he).trans (hAppend b))
  let starts : Finset Front := Finset.univ.filter fun p ↦ List.ofFn p ∈ A.accepted A.start k
  let completions (p : Front) : Finset Back := Finset.univ.filter fun q ↦
    completionDisplacement (prefixTurnState p).1 (List.ofFn q) = -step 3 - (prefixTurnState p).2
  have hStarts : starts.card ≤ (A.accepted A.start k).card := by
    exact Finset.card_le_card_of_injOn List.ofFn (fun _ hw ↦ (Finset.mem_filter.mp hw).2) List.ofFn_injective.injOn
  have hDec : @Finset.filter (Fin (k + 8) → Fin 3) isPolygon (Classical.decPred _) Finset.univ =
      Finset.univ.filter (isPolygon (k := k + 8)) := Finset.filter_congr_decidable _ _ _
  rw [hDec]
  calc
    _ ≤ (starts.sigma completions).card := by
      refine Finset.card_le_card_of_injOn cut (fun w hw ↦ ?_) hi.injOn
      have hWord := (Finset.mem_filter.mp hw).2
      rw [← hAppend w] at hWord
      have ha := A.accepts_polygon hWord
      rw [List.ofFn_fin_append] at ha
      have hf := A.accepted_prefix (List.ofFn (cut w).1) (List.ofFn (cut w).2) (by simpa using ha)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, polygon_append_prescribes_completion _ _ hWord⟩⟩
    _ = ∑ p ∈ starts, (completions p).card := Finset.card_sigma _ _
    _ ≤ ∑ _ ∈ starts, (234 : ℕ) := Finset.sum_le_sum fun p _ ↦ eightTurnCompletionCard_le _ _
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 234 hStarts

/-- For length at least ten, apply the memory count to just the prefix
and pay for the last eight variable turns by their forced displacement. -/
theorem elementaryPolygonCount_add_three_le_of_row_potential (weight : State → ℝ) {rate : ℝ} (hRate : 0 ≤ rate)
    (hWeight : ∀ s, 1 ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s) (n : ℕ) :
    (elementaryPolygonCount (n + 3) : ℝ) ≤ 234 * weight A.start * rate ^ (2 * n) := by
  classical
  have hc : elementaryPolygonCount (n + 3) ≤ 234 * (A.accepted A.start (2 * n)).card := by
    unfold elementaryPolygonCount
    rw [show 2 * (n + 3) + 2 = 2 * n + 8 by omega]
    have hDec : @Finset.filter (Fin (2 * n + 8) → Fin 3) isPolygon (Classical.decPred _) Finset.univ =
        Finset.univ.filter (isPolygon (k := 2 * n + 8)) := Finset.filter_congr_decidable _ _ _
    rw [← hDec]
    exact A.polygonWords_card_le_with_accepted_prefix (2 * n)
  calc
    _ ≤ (234 : ℝ) * ((A.accepted A.start (2 * n)).card : ℝ) := by exact_mod_cast hc
    _ ≤ 234 * (weight A.start * rate ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left (A.accepted_card_le weight hRate hWeight hRow _ _) (by norm_num)
    _ = _ := by ring

/-- A geometric remainder with the eight-turn completion factor. -/
theorem polygonSeries_prefix_tail_with_completion (weight : State → ℝ) {rate : ℝ} (hRate : 0 ≤ rate)
    (hWeight : ∀ s, 1 ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s)
    {z : ℝ} (hz : 0 ≤ z) (hSubcritical : rate * z < 1) (K : ℕ) :
    let base := (rate * z) ^ 2
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) ∧
      elementaryPolygonSeries z ≤
        (∑ k ∈ Finset.range (K + 3), (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        234 * weight A.start * z ^ 10 * base ^ K / (1 - base) := by
  let base := (rate * z) ^ 2
  let amp := 234 * weight A.start * z ^ 10
  let a (k : ℕ) := (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  have hBase₀ : 0 ≤ base := sq_nonneg _
  have hBase : base < 1 := by
    dsimp only [base]
    simpa only [one_pow] using pow_lt_pow_left₀ hSubcritical (mul_nonneg hRate hz) (show 2 ≠ 0 by decide)
  have hGeom := summable_geometric_of_lt_one hBase₀ hBase
  have hDominates (k : ℕ) : a (k + 3) ≤ amp * base ^ k := by
    calc
      _ ≤ (234 * weight A.start * rate ^ (2 * k)) * z ^ (2 * (k + 3) + 4) :=
        mul_le_mul_of_nonneg_right (A.elementaryPolygonCount_add_three_le_of_row_potential weight hRate hWeight hRow k)
          (pow_nonneg hz _)
      _ = _ := by
        dsimp only [amp, base]
        rw [show 2 * (k + 3) + 4 = 2 * k + 10 by omega, pow_add z, pow_mul rate, pow_mul z, mul_pow, mul_pow]
        ring
  have hSummable : Summable a := (summable_nat_add_iff 3).mp
    (Summable.of_nonneg_of_le (fun k ↦ by dsimp only [a]; positivity) hDominates (hGeom.mul_left amp))
  refine ⟨hSummable, ?_⟩
  have hTail (k : ℕ) : a (k + (K + 3)) ≤ (amp * base ^ K) * base ^ k := by
    rw [← Nat.add_assoc]
    exact (hDominates (k + K)).trans_eq (by rw [pow_add]; ring)
  have hSumTail := ((summable_nat_add_iff (K + 3)).mpr hSummable).tsum_le_tsum hTail
    (hGeom.mul_left (amp * base ^ K))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hBase₀ hBase, ← div_eq_mul_inv] at hSumTail
  change (∑' k, a k) ≤ (∑ k ∈ Finset.range (K + 3), a k) + amp * base ^ K / (1 - base)
  rw [← hSummable.sum_add_tsum_nat_add (K + 3)]
  exact add_le_add_right hSumTail _

end PEPSProofs.ReadoutBorn.ContourMemoryAutomaton
