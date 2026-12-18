import PEPSProofs.ReadoutContourCountFiniteDCompletion

/-! A short contour certificate at radius 63/200. The last eight
variable turns must have the displacement prescribed by the prefix. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- Translating the initial vertex translates the final vertex. -/
theorem advanceTurn_translate (word : List (Fin 3)) (h : Fin 4) (p q : ℤ × ℤ) :
    word.foldl advanceTurn (h, p + q) =
      ((word.foldl advanceTurn (h, q)).1, p + (word.foldl advanceTurn (h, q)).2) := by
  induction word generalizing h q with
  | nil => rfl
  | cons r word ih =>
    simp only [List.foldl_cons, advanceTurn]
    rw [add_assoc, ih]

/-- The final vertex can be computed by folding straight over the relative turns. -/
theorem foldl_turn_scanl (word : List (Fin 3)) (h : Fin 4) (p : ℤ × ℤ) :
    (word.scanl turn h).foldl (fun q d ↦ q + step d) p =
      (word.foldl advanceTurn (h, p + step h)).2 := by
  induction word generalizing h p with
  | nil => simp
  | cons r word ih =>
    simp only [List.scanl_cons, List.foldl_cons, advanceTurn]
    exact ih (turn h r) (p + step h)

private theorem polygonEnd_eq {k : ℕ} {word : Fin k → Fin 3} (h : isPolygon word) :
    ((List.ofFn word).foldl advanceTurn (0, step 0)).2 + step 3 = 0 := by
  have hp := h.1
  unfold polygonVertices at hp
  rw [List.getLast?_tail, ite_eq_right (by simp [polygonDirections]), List.getLast?_scanl] at hp
  have he := Option.some.inj hp
  change (polygonDirections word).foldl (fun p d ↦ p + step d) 0 = 0 at he
  rw [polygonDirections, List.foldl_append, foldl_turn_scanl] at he
  simpa using he

/-- The heading and net displacement after the fixed first edge and a prefix. -/
def prefixTurnState {k : ℕ} (p : Fin k → Fin 3) : Fin 4 × (ℤ × ℤ) :=
  (List.ofFn p).foldl advanceTurn (0, step 0)

theorem polygon_append_prescribes_completion {k : ℕ} (p : Fin k → Fin 3) (q : Fin 8 → Fin 3)
    (h : isPolygon (Fin.append p q)) :
    completionDisplacement (prefixTurnState p).1 (List.ofFn q) = -step 3 - (prefixTurnState p).2 := by
  have hEnd := polygonEnd_eq h
  rw [List.ofFn_fin_append, List.foldl_append] at hEnd
  change ((List.ofFn q).foldl advanceTurn ((prefixTurnState p).1, (prefixTurnState p).2)).2 + step 3 = 0 at hEnd
  rw [← add_zero ((prefixTurnState p).2), advanceTurn_translate] at hEnd
  change (prefixTurnState p).2 + completionDisplacement (prefixTurnState p).1 (List.ofFn q) + step 3 = 0 at hEnd
  calc
    _ = ((prefixTurnState p).2 + completionDisplacement (prefixTurnState p).1 (List.ofFn q) + step 3) -
        step 3 - (prefixTurnState p).2 := by abel
    _ = _ := by rw [hEnd, zero_sub]

private theorem polygonWords_card_le_with_completion (k : ℕ) :
    (@Finset.filter (Fin (k + 8) → Fin 3) isPolygon (Classical.decPred _) Finset.univ).card ≤ 234 * 3 ^ k := by
  classical
  let Prefix := Fin k → Fin 3
  let Suffix := Fin 8 → Fin 3
  let cut (w : Fin (k + 8) → Fin 3) : Σ _ : Prefix, Suffix :=
    ⟨fun i ↦ w (i.castAdd 8), fun i ↦ w (i.natAdd k)⟩
  have hAppend (w : Fin (k + 8) → Fin 3) : Fin.append (cut w).1 (cut w).2 = w :=
    Fin.append_castAdd_natAdd
  have hi : Function.Injective cut := fun a b he ↦
    (hAppend a).symm.trans ((congrArg (fun pair : Σ _ : Prefix, Suffix ↦ Fin.append pair.1 pair.2) he).trans (hAppend b))
  let completions (p : Prefix) : Finset Suffix := Finset.univ.filter fun q ↦
    completionDisplacement (prefixTurnState p).1 (List.ofFn q) = -step 3 - (prefixTurnState p).2
  let codes := (Finset.univ : Finset Prefix).sigma completions
  calc
    _ ≤ codes.card := by
      refine Finset.card_le_card_of_injOn cut (fun w hw ↦ ?_) hi.injOn
      have hDec : @Finset.filter (Fin (k + 8) → Fin 3) isPolygon (Classical.decPred _) Finset.univ =
          Finset.univ.filter (isPolygon (k := k + 8)) := Finset.filter_congr_decidable _ _ _
      rw [hDec] at hw
      have hWord := (Finset.mem_filter.mp hw).2
      rw [← hAppend w] at hWord
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        polygon_append_prescribes_completion _ _ hWord⟩⟩
    _ = ∑ p : Prefix, (completions p).card := Finset.card_sigma _ _
    _ ≤ ∑ _ : Prefix, (234 : ℕ) := Finset.sum_le_sum fun p _ ↦ eightTurnCompletionCard_le _ _
    _ = _ := by simp [Prefix, Nat.mul_comm]

/-- For lengths at least ten, charge the first turns freely and the
last eight by the exact witness-dependent completion count. -/
theorem elementaryPolygonCount_add_three_le (n : ℕ) : elementaryPolygonCount (n + 3) ≤ 234 * 3 ^ (2 * n) := by
  classical
  unfold elementaryPolygonCount
  have hDim : 2 * (n + 3) + 2 = 2 * n + 8 := by omega
  rw [hDim]
  have hDec : @Finset.filter (Fin (2 * n + 8) → Fin 3) isPolygon (Classical.decPred _) Finset.univ =
      Finset.univ.filter (isPolygon (k := 2 * n + 8)) := Finset.filter_congr_decidable _ _ _
  rw [← hDec]
  exact polygonWords_card_le_with_completion (2 * n)

theorem elementaryPolygonCount_two : elementaryPolygonCount 2 = 7 := by decide +kernel

theorem finiteD_polygonWeights_summable :
    Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * (63 / 200 : ℝ) ^ (2 * n + 4)) := by
  let z : ℝ := 63 / 200
  apply (summable_nat_add_iff 3).mp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    ((summable_geometric_of_lt_one (show 0 ≤ 9 * z ^ 2 by positivity)
      (show 9 * z ^ 2 < 1 by norm_num [z])).mul_left (234 * z ^ 10))
  intro n
  calc
    _ ≤ (234 * (3 : ℝ) ^ (2 * n)) * z ^ (2 * (n + 3) + 4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast elementaryPolygonCount_add_three_le n) (by positivity)
    _ = _ := by rw [show 2 * (n + 3) + 4 = 2 * n + 10 by omega, pow_add z, pow_mul z, pow_mul (3 : ℝ), mul_pow]; norm_num; ring

theorem finiteD_polygonSeries_le :
    0 ≤ elementaryPolygonSeries (63 / 200) ∧ elementaryPolygonSeries (63 / 200) ≤ 34 / 1000 := by
  let z : ℝ := 63 / 200
  let w (n : ℕ) := (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)
  have hs : Summable w := finiteD_polygonWeights_summable
  have hTail := (summable_nat_add_iff 3).mpr hs
  have hGeom : Summable (fun n : ℕ ↦ 234 * z ^ 10 * (9 * z ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 9 * z ^ 2) (by norm_num [z] : 9 * z ^ 2 < 1)).mul_left _
  have hBound (n : ℕ) : w (n + 3) ≤ 234 * z ^ 10 * (9 * z ^ 2) ^ n := by
    dsimp only [w]
    calc
      _ ≤ (234 * (3 : ℝ) ^ (2 * n)) * z ^ (2 * (n + 3) + 4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast elementaryPolygonCount_add_three_le n) (by positivity)
      _ = _ := by rw [show 2 * (n + 3) + 4 = 2 * n + 10 by omega, pow_add z, pow_mul z, pow_mul (3 : ℝ), mul_pow]; norm_num; ring
  have hSeries := hTail.tsum_le_tsum hBound hGeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity : 0 ≤ 9 * z ^ 2) (by norm_num [z] : 9 * z ^ 2 < 1)] at hSeries
  constructor
  · exact tsum_nonneg (fun _ ↦ by positivity)
  · change ∑' n, w n ≤ _
    rw [← hs.sum_add_tsum_nat_add 3]
    calc
      _ ≤ (∑ n ∈ Finset.range 3, w n) + 234 * z ^ 10 * (1 - 9 * z ^ 2)⁻¹ := add_le_add_right hSeries _
      _ ≤ _ := by norm_num [w, z, Finset.sum_range_succ, elementaryPolygonCount_zero,
        elementaryPolygonCount_one, elementaryPolygonCount_two]

end PEPSProofs.ReadoutBorn
