import PEPSProofs.ReadoutContourCountFiniteDLongRootedTail

/-! A finite state recurrence counts accepted prefixes. A checked
length seed allows the rate comparison to start after a finite
transient, including states which have no surviving continuation. -/

namespace PEPSProofs.ReadoutBorn

open scoped BigOperators

/-- Count accepted words by dynamic programming. The same recurrence
can be checked layer by layer on a supplied finite table. -/
def contourAcceptCount {State : Type*} (next : State → Fin 3 → Option State) : ℕ → State → ℕ
  | 0, _ => 1
  | k + 1, s => ∑ a : Fin 3, (next s a).elim 0 (contourAcceptCount next k)

/-- Check all layers of a finite count table by one-step recurrences.
The table may be computed with a rolling array or supplied as data. -/
def checkContourCountPrefix {n : ℕ} (next : Fin n → Fin 3 → Option (Fin n))
    (last : ℕ) (rows : ℕ → Fin n → ℕ) : Bool :=
  (List.range (last + 1)).all fun k ↦ (List.finRange n).all fun s ↦
    match k with
    | 0 => decide (rows 0 s = 1)
    | j + 1 => decide (rows (j + 1) s = ∑ a : Fin 3, (next s a).elim 0 (rows j))

theorem contourAcceptCount_eq_of_prefix_check {n : ℕ} {next : Fin n → Fin 3 → Option (Fin n)}
    {last : ℕ} {rows : ℕ → Fin n → ℕ} (h : checkContourCountPrefix next last rows = true)
    {k : ℕ} (hk : k ≤ last) (s : Fin n) : contourAcceptCount next k s = rows k s := by
  have hCell (k : ℕ) (hk : k ≤ last) (s : Fin n) :=
    List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.mpr (by omega))) s (List.mem_finRange s)
  induction k generalizing s with
  | zero => exact (of_decide_eq_true (hCell 0 hk s)).symm
  | succ k ih =>
    rw [contourAcceptCount, of_decide_eq_true (hCell (k + 1) hk s)]
    apply Finset.sum_congr rfl
    intro a _
    cases next s a with
    | none => rfl
    | some t => exact ih (by omega) t

namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

theorem accepted_card_eq_count (k : ℕ) (s : State) :
    (A.accepted s k).card = contourAcceptCount A.next k s := by
  induction k generalizing s with
  | zero => simp [accepted, contourAcceptCount]
  | succ k ih =>
    rw [accepted, contourAcceptCount, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      cases h : A.next s a with
      | none => simp
      | some t => simpa [Finset.card_image_of_injective _ List.cons_injective] using ih t
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro xs hx hy
      cases ha : A.next s a with
      | none => simp [ha] at hx
      | some sa =>
        cases hb : A.next s b with
        | none => simp [hb] at hy
        | some sb =>
          simp only [ha, hb, Option.elim_some, Finset.mem_image] at hx hy
          obtain ⟨_, _, rfl⟩ := hx
          obtain ⟨_, _, he⟩ := hy
          exact hab (List.cons.inj he).1.symm

/-- After a finite accepted-count seed, a comparison vector may vanish
at states with no accepted length-seed continuation. -/
theorem accepted_card_le_from_seed (seed : ℕ) (weight : State → ℝ) {rate : ℝ} (hRate : 0 ≤ rate)
    (hSeed : ∀ s, (contourAcceptCount A.next seed s : ℝ) ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s)
    (k : ℕ) (s : State) : ((A.accepted s (seed + k)).card : ℝ) ≤ weight s * rate ^ k := by
  rw [A.accepted_card_eq_count]
  induction k generalizing s with
  | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using hSeed s
  | succ k ih =>
    rw [Nat.add_succ, contourAcceptCount, Nat.cast_sum]
    calc
      _ ≤ ∑ a : Fin 3, (A.next s a).elim 0 weight * rate ^ k := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        cases h : A.next s a with
        | none => simp
        | some t => simpa using ih t
      _ = (∑ a : Fin 3, (A.next s a).elim 0 weight) * rate ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ (rate * weight s) * rate ^ k := mul_le_mul_of_nonneg_right (hRow s) (pow_nonneg hRate _)
      _ = _ := by rw [pow_succ]; ring

/-- Apply the seeded potential to the directed contour coefficient
after assigning the final eight turns to the checked completion cap. -/
theorem elementaryPolygonCount_le_rooted_from_seed (seed : ℕ) (weight : State → ℝ)
    {rate : ℝ} (hRate : 0 ≤ rate)
    (hSeed : ∀ s, (contourAcceptCount A.next seed s : ℝ) ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s)
    (n : ℕ) (hn : seed ≤ 2 * n + 1) :
    (elementaryPolygonCount (n + 3) : ℝ) ≤
      (2 * 234) * weight A.start * rate ^ (2 * n + 1 - seed) / (2 * (n : ℝ) + 10) := by
  have hCard : 2 * (2 * ((n : ℝ) + 3) + 4) * (elementaryPolygonCount (n + 3) : ℝ) ≤
      (4 * 234) * (A.accepted A.start (2 * n + 1)).card := by
    exact_mod_cast A.directedPolygonCount_le_accepted_card_with_completion n
  have hCount := A.accepted_card_le_from_seed seed weight hRate hSeed hRow (2 * n + 1 - seed) A.start
  rw [Nat.add_sub_of_le hn] at hCount
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hCard, hCount]

end ContourMemoryAutomaton

namespace ContourMemoryData

variable {n : ℕ} (data : ContourMemoryData n)

/-- Check a seed produced by the finite count recurrence and a separate
row potential. Its weights may vanish. The base memory table supplies the
certified transitions. -/
def checkSeed (seed : ℕ) (rows : ℕ → Fin n → ℕ) (weight : Fin n → ℕ)
    (numerator denominator : ℕ) : Bool :=
  data.check && checkContourCountPrefix data.next seed rows && decide (0 < denominator) &&
    (List.finRange n).all fun s ↦ decide (rows seed s ≤ weight s) &&
      decide (denominator * (∑ a : Fin 3, (data.next s a).elim 0 weight) ≤ numerator * weight s)

private theorem checkedSeed {seed : ℕ} {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ}
    {numerator denominator : ℕ} (h : data.checkSeed seed rows weight numerator denominator = true) :
    data.check = true ∧ checkContourCountPrefix data.next seed rows = true ∧ 0 < denominator ∧
      ∀ s, rows seed s ≤ weight s ∧
        denominator * (∑ a : Fin 3, (data.next s a).elim 0 weight) ≤ numerator * weight s := by
  simpa [checkSeed, List.all_eq_true, and_assoc] using h

/-- A checked terminal count table can replace the uniform terminal
condition in the directed closure coefficient bound. -/
theorem rooted_coefficient_le_of_seed_check {seed : ℕ} {rows : ℕ → Fin n → ℕ}
    {weight : Fin n → ℕ} {numerator denominator : ℕ}
    (h : data.checkSeed seed rows weight numerator denominator = true)
    (k : ℕ) (hk : seed ≤ 2 * k + 1) :
    (elementaryPolygonCount (k + 3) : ℝ) ≤
      (2 * 234) * (weight data.start : ℝ) *
        (((numerator : ℝ) / denominator) ^ (2 * k + 1 - seed)) / (2 * (k : ℝ) + 10) := by
  obtain ⟨hBase, hTable, hDen, hRows⟩ := data.checkedSeed h
  let A := data.toAutomaton hBase
  have hDenR : (0 : ℝ) < denominator := by exact_mod_cast hDen
  apply A.elementaryPolygonCount_le_rooted_from_seed seed (fun s ↦ (weight s : ℝ))
    (div_nonneg (Nat.cast_nonneg _) hDenR.le) _ _ k hk
  · intro s
    change (contourAcceptCount data.next seed s : ℝ) ≤ (weight s : ℝ)
    rw [contourAcceptCount_eq_of_prefix_check hTable le_rfl]
    exact_mod_cast (hRows s).1
  · intro s
    have hCast (a : Fin 3) : (A.next s a).elim (0 : ℝ) (fun t ↦ (weight t : ℝ)) =
        (↑((data.next s a).elim (0 : ℕ) weight) : ℝ) := by
      change (data.next s a).elim (0 : ℝ) _ = _
      cases data.next s a <;> simp
    simp only [hCast, ← Nat.cast_sum]
    rw [div_mul_eq_mul_div, le_div_iff₀ hDenR, mul_comm _ (denominator : ℝ)]
    exact_mod_cast (hRows s).2

end ContourMemoryData

end PEPSProofs.ReadoutBorn
