import PEPSProofs.ReadoutContourCountFiniteDLongSimpleClosure

/-! A short exact endpoint checker prunes revisits before counting
displacements. The endpoint test counts modular bins, which safely
upper-bound every exact displacement class. -/

namespace PEPSProofs.ReadoutBorn

private def simpleWalkBlocks : ℕ → (Fin 4 × (ℤ × ℤ)) → List (ℤ × ℤ) → List (List (Fin 3))
  | 0, _, _ => [[]]
  | k + 1, s, used => (List.finRange 3).flatMap fun r ↦
    let next := advanceTurn s r
    if next.2 ∈ s.2 :: used then []
    else (simpleWalkBlocks k next (s.2 :: used)).map (List.cons r)

private theorem before_scan_head_mem {word : List (Fin 3)} (s : Fin 4 × (ℤ × ℤ)) :
    s.2 ∈ (word.scanl advanceTurn s).map Prod.snd := by
  exact List.mem_map.mpr ⟨s, List.mem_of_head? List.head?_scanl, rfl⟩

private theorem mem_simpleWalkBlocks (word : List (Fin 3)) (s : Fin 4 × (ℤ × ℤ))
    (used : List (ℤ × ℤ)) (h : (((word.scanl advanceTurn s).map Prod.snd) ++ used).Nodup) :
    word ∈ simpleWalkBlocks word.length s used := by
  induction word generalizing s used with
  | nil => simp [simpleWalkBlocks]
  | cons r word ih =>
    let next := advanceTurn s r
    let tail := (word.scanl advanceTurn next).map Prod.snd
    have ht : (tail ++ s.2 :: used).Nodup := by
      apply List.perm_middle.nodup_iff.mpr
      simpa only [List.scanl_cons, List.map_cons, List.cons_append] using h
    have ht' : next.2 ∉ s.2 :: used := by
      intro hm
      exact (List.nodup_append.mp ht).2.2 _ (before_scan_head_mem next) _ hm rfl
    rw [List.length_cons, simpleWalkBlocks]
    refine List.mem_flatMap.mpr ⟨r, List.mem_finRange _, ?_⟩
    dsimp only
    rw [ite_eq_right ht']
    exact List.mem_map.mpr ⟨word, ih next (s.2 :: used) ht, rfl⟩

private def shortDisplacementBin (p : ℤ × ℤ) : Fin (17 * 17) :=
  ⟨(p.1 % 17).toNat + 17 * (p.2 % 17).toNat, by
    have hx := Int.emod_lt_of_pos p.1 (by decide : (0 : ℤ) < 17)
    have hy := Int.emod_lt_of_pos p.2 (by decide : (0 : ℤ) < 17)
    omega⟩

private def simpleEightBins (heading : Fin 4) : List ℕ :=
  (simpleWalkBlocks 8 (heading, 0) []).map
    (fun word ↦ (shortDisplacementBin (completionDisplacement heading word)).val)

private def checkSimpleEightBins (heading : Fin 4) : Bool :=
  let bins := simpleEightBins heading
  (List.range 17).all fun row ↦
    let matching := bins.filter (fun x ↦ decide (x / 17 = row))
    (List.range 17).all fun col ↦ decide (matching.count (col + 17 * row) ≤ 118)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem simpleEightBins_checked (heading : Fin 4) :
    checkSimpleEightBins heading = true := by
  fin_cases heading <;> decide +kernel

private theorem simpleEightBins_count_le (heading : Fin 4) (p : Fin (17 * 17)) :
    (simpleEightBins heading).count p.val ≤ 118 := by
  have hCheck := simpleEightBins_checked heading
  unfold checkSimpleEightBins at hCheck
  have hRow : p.val / 17 ∈ List.range 17 := List.mem_range.mpr (by have := p.isLt; omega)
  have hCol : p.val % 17 ∈ List.range 17 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hCheck _ hRow) _ hCol)
  rw [Nat.mod_add_div, List.count_filter (by simp)] at h
  exact h

/-- Among simple eight-turn walks, at most 118 attain any given exact
displacement, independently of the entering heading. -/
theorem eightSimpleTurnCompletionCard_le (heading : Fin 4) (target : ℤ × ℤ) :
    (simpleTurnCompletions 8 heading target).card ≤ 118 := by
  classical
  let p := shortDisplacementBin target
  let candidates := (simpleWalkBlocks 8 (heading, 0) []).filter fun word ↦
    decide (shortDisplacementBin (completionDisplacement heading word) = p)
  have hSub : (simpleTurnCompletions 8 heading target).image List.ofFn ⊆ candidates.toFinset := by
    intro word hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp hu).2
    have hMem := mem_simpleWalkBlocks (List.ofFn u) (heading, 0) [] (by
      simpa only [List.append_nil, simpleTurnBlock] using hs)
    rw [List.length_ofFn] at hMem
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hMem, decide_eq_true (congrArg shortDisplacementBin hd)⟩)
  calc
    _ = ((simpleTurnCompletions 8 heading target).image List.ofFn).card :=
      (Finset.card_image_of_injective _ List.ofFn_injective).symm
    _ ≤ candidates.toFinset.card := Finset.card_le_card hSub
    _ ≤ candidates.length := List.toFinset_card_le _
    _ ≤ 118 := by
      have hCount := simpleEightBins_count_le heading p
      simpa [simpleEightBins, candidates, List.count, List.countP_eq_length_filter, List.filter_map,
        Fin.ext_iff, Function.comp_def, Bool.beq_eq_decide_eq] using hCount

end PEPSProofs.ReadoutBorn
