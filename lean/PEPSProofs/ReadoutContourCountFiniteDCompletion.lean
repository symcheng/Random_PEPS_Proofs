import PEPSProofs.ReadoutContourCountPolygons

/-! Small exact endpoint certificate for eight nonreversing steps.
The enumeration uses the same turns and steps as the polygon encoder. -/

namespace PEPSProofs.ReadoutBorn

/-- Walk state after a relative turn, with cumulative displacement. -/
def advanceTurn (s : Fin 4 × (ℤ × ℤ)) (r : Fin 3) : Fin 4 × (ℤ × ℤ) :=
  let d := turn s.1 r
  (d, s.2 + step d)

def completionDisplacement (head : Fin 4) (word : List (Fin 3)) : ℤ × ℤ :=
  (word.foldl advanceTurn (head, 0)).2

private def turnWords : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => [0, 1, 2].flatMap fun r ↦ (turnWords n).map (List.cons r)

private theorem ofFn_mem_turnWords {n : ℕ} (word : Fin n → Fin 3) : List.ofFn word ∈ turnWords n := by
  induction n with
  | zero => simp [turnWords]
  | succ n ih =>
    have hHead : word 0 ∈ ([0, 1, 2] : List (Fin 3)) := by
      generalize word 0 = r
      fin_cases r <;> decide +kernel
    rw [List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨word 0, hHead, List.mem_map.mpr ⟨_, ih _, rfl⟩⟩

private def displacementBin (p : ℤ × ℤ) : Fin (17 * 17) :=
  ⟨(p.1 % 17).toNat + 17 * (p.2 % 17).toNat, by
    have hx := Int.emod_lt_of_pos p.1 (by decide : (0 : ℤ) < 17)
    have hy := Int.emod_lt_of_pos p.2 (by decide : (0 : ℤ) < 17)
    omega⟩

private def completionBins (head : Fin 4) : List ℕ :=
  (turnWords 8).map (fun word ↦ (displacementBin (completionDisplacement head word)).val)

private def checkCompletionBins (bins : List ℕ) : Bool :=
  (List.range 17).all fun row ↦
    let matching := bins.filter (fun x ↦ decide (x / 17 = row))
    (List.range 17).all fun col ↦ decide (matching.count (col + 17 * row) ≤ 234)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem completionBins_checked :
    ([0, 1, 2, 3] : List (Fin 4)).all (fun h ↦ checkCompletionBins (completionBins h)) = true := by
  decide +kernel

private theorem completionBins_count_le (head : Fin 4) (p : Fin (17 * 17)) :
    (completionBins head).count p.val ≤ 234 := by
  have hd : head ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases head <;> decide +kernel
  have hChecked := List.all_eq_true.mp completionBins_checked head hd
  unfold checkCompletionBins at hChecked
  have hRow : p.val / 17 ∈ List.range 17 := List.mem_range.mpr (by have := p.isLt; omega)
  have hCol : p.val % 17 ∈ List.range 17 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hChecked _ hRow) _ hCol
  have hCnt := of_decide_eq_true hc
  rw [Nat.mod_add_div] at hCnt
  have he : ((completionBins head).filter (fun x ↦ decide (x / 17 = p.val / 17))).count p.val =
      (completionBins head).count p.val := List.count_filter (by simp)
  exact he ▸ hCnt

/-- At most 234 eight-turn words can land at a specified displacement,
independently of the entering heading. -/
theorem eightTurnCompletionCard_le (head : Fin 4) (target : ℤ × ℤ) :
    ({w : Fin 8 → Fin 3 | completionDisplacement head (List.ofFn w) = target} : Finset _).card ≤ 234 := by
  classical
  let p := displacementBin target
  let candidates := (turnWords 8).filter (fun word ↦ decide (displacementBin (completionDisplacement head word) = p))
  let exactWords : Finset (Fin 8 → Fin 3) := Finset.univ.filter fun w ↦ completionDisplacement head (List.ofFn w) = target
  have hSub : exactWords.image List.ofFn ⊆ candidates.toFinset := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have h := (Finset.mem_filter.mp hu).2
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨ofFn_mem_turnWords u, decide_eq_true (congrArg displacementBin h)⟩
  calc
    _ = (exactWords.image List.ofFn).card := (Finset.card_image_of_injective _ List.ofFn_injective).symm
    _ ≤ candidates.toFinset.card := Finset.card_le_card hSub
    _ ≤ candidates.length := List.toFinset_card_le _
    _ ≤ 234 := by
      have hCount := completionBins_count_le head p
      simpa [completionBins, candidates, List.count, List.countP_eq_length_filter, List.filter_map,
        Fin.ext_iff, Function.comp_def, Bool.beq_eq_decide_eq] using hCount

end PEPSProofs.ReadoutBorn
