import PEPSProofs.CheckerboardSevenPolygonSeries
import PEPSProofs.ReadoutContourCountFiniteDLongPackedEndpoint
import PEPSProofs.ReadoutContourCountFiniteDLongTenReturnCertificates

/-! The last edge cannot be west after normalizing the first edge to east.
A digit counts the accepted words at a packed endpoint, allowing collisions. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

def closingHeading (h : Fin 4) : Bool := decide (h ≠ 2)

def closingPacked {S : Type*} (A : ContourMemoryAutomaton S) (k : ℕ) (h : Fin 4) : ℕ :=
  packedTerminalCount closingHeading A.next 120 76 k A.start h

def closingDigit (code j : ℕ) : ℕ := (code >>> (120 * j)) % 2 ^ 120

theorem closingPacked_sum {S : Type*} (A : ContourMemoryAutomaton S) (k : ℕ) (h : Fin 4) :
    closingPacked A k h =
      ∑ w ∈ (A.accepted A.start k).filter (fun w ↦ w.foldl turn h ≠ 2),
        (2 ^ 120) ^ packedTurnIndex 76 h w := by
  rw [closingPacked, A.packedTerminalCount_eq_sum, Finset.sum_filter]
  simp only [closingHeading, decide_eq_true_eq]

theorem closingCodes_le_digit {S : Type*} (A : ContourMemoryAutomaton S)
    {k : ℕ} (hk : k ≤ 75) (h : Fin 4) (p : ℤ × ℤ) (j : ℕ)
    (hj : ∀ w ∈ closingCodes A k h p, packedTurnIndex 76 h w = j) :
    (closingCodes A k h p).card ≤ closingDigit (closingPacked A k h) j := by
  let words := (A.accepted A.start k).filter (fun w ↦ w.foldl turn h ≠ 2)
  have hSize : words.card < 2 ^ 120 := calc
    _ ≤ _ := Finset.card_filter_le _ _
    _ ≤ 3 ^ k := A.accepted_card_le_three_pow k A.start
    _ ≤ 3 ^ 75 := Nat.pow_le_pow_right (by decide) hk
    _ < 2 ^ 120 := by decide +kernel
  rw [closingDigit, Nat.shiftRight_eq_div_pow, pow_mul, closingPacked_sum,
    packedDistribution_digit words _ (by decide) hSize]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨ha, he, _⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, he⟩, hj w hw⟩

theorem accepted_word_length {S : Type*} (A : ContourMemoryAutomaton S)
    {k : ℕ} {s : S} {w : List (Fin 3)} (hw : w ∈ A.accepted s k) : w.length = k := by
  induction k generalizing w s with
  | zero => simpa [ContourMemoryAutomaton.accepted] using hw
  | succ k ih =>
    rw [ContourMemoryAutomaton.accepted] at hw
    obtain ⟨r, _, h⟩ := Finset.mem_biUnion.mp hw
    cases hn : A.next s r with
    | none => simp [hn] at h
    | some t =>
      simp only [hn, Option.elim_some, Finset.mem_image] at h
      obtain ⟨u, hu, rfl⟩ := h
      rw [List.length_cons, ih hu]

theorem closingCodes_center {S : Type*} (A : ContourMemoryAutomaton S)
    (i : ℕ) (hi : i < 29) :
    (closingCodes A (2 * (8 + i) + 3) 0 (-step 0)).card ≤
      closingDigit (closingPacked A (2 * (8 + i) + 3) 0) ((9 + i) * 77) := by
  apply closingCodes_le_digit A (by omega)
  intro w hw
  obtain ⟨ha, _, hp⟩ := Finset.mem_filter.mp hw
  have he := packedTurnIndex_eq 76 0 w
  rw [hp, accepted_word_length A ha, show -step 0 = (-1, (0 : ℤ)) by decide] at he
  dsimp only at he
  omega

theorem closingCodes_uniform {S : Type*} (A : ContourMemoryAutomaton S) (h : Fin 4)
    (hc : ∀ j < 4236, closingDigit (closingPacked A 55 h) j ≤ closingTailCap)
    (p : ℤ × ℤ) : (closingCodes A 55 h p).card ≤ closingTailCap := by
  by_cases hne : (closingCodes A 55 h p).Nonempty
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨hau, _, hpu⟩ := Finset.mem_filter.mp hu
    have hb := packedTurnIndex_le 76 h u
    rw [accepted_word_length A hau] at hb
    refine (closingCodes_le_digit A (by decide) h p (packedTurnIndex 76 h u) ?_).trans (hc _ (by omega))
    intro w hw
    obtain ⟨haw, _, hpw⟩ := Finset.mem_filter.mp hw
    have he := packedTurnIndex_eq 76 h w
    have he' := packedTurnIndex_eq 76 h u
    rw [hpw, accepted_word_length A haw] at he
    rw [hpu, accepted_word_length A hau] at he'
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

def closingRoot (k : ℕ) (h : Fin 4) : ℕ :=
  packedTerminalCount closingHeading TenReturnData.data.next 120 76 k TenReturnData.data.start h

def closingStripChecked (x : ℕ) : Bool :=
  (List.range 4236).all fun j ↦ decide (closingDigit x j ≤ closingTailCap)

def closingCentersChecked : Prop :=
  ∀ i < 29, closingDigit (closingRoot (2 * (8 + i) + 3) 0) ((9 + i) * 77) ≤ closingCaps[i]?.getD 0

theorem polygonSeries_of_closingDigits
    (hs : closingCentersChecked)
    (hc : ∀ h, closingStripChecked (closingRoot 55 h) = true) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  let A := TenReturnData.data.toAutomaton TenReturnData.data_checked
  apply polygonSeries_of_closingCodes A
  · exact fun i hi ↦ (closingCodes_center A i hi).trans (hs i hi)
  · intro h
    apply closingCodes_uniform A h
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp (hc h) j (List.mem_range.mpr hj))

end PEPSProofs.ReadoutBorn
