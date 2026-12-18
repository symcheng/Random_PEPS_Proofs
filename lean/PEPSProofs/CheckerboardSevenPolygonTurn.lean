import PEPSProofs.ReadoutContourCountFiniteDLongPackedEndpoint

/-! Close a directed simple polygon without returning along its first edge. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem turn_fold_heading (ts : List (Fin 3)) (a : Fin 4) (p : ℤ × ℤ) :
    (ts.foldl advanceTurn (a, p)).1 = ts.foldl turn a := by
  induction ts generalizing a p with
  | nil => rfl
  | cons r ts ih => exact ih (turn a r) (p + step (turn a r))

theorem polygon_last_heading (n : ℕ) (x : PolygonWord n × Bool × Fin (2 * n + 4))
    {a : Fin 4} {ts : List (Fin 3)}
    (hClosed : ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0) =
      List.ofFn (polygonDirectedTraversal n x) ++ [0]) :
    ts.foldl turn a ≠ a + 2 := by
  have hLen := congrArg List.length hClosed
  simp only [List.length_scanl, List.length_append, List.length_ofFn, List.length_singleton] at hLen
  have hN := polygonDirected_relativeScan_nodup n x hClosed
  have hEnd := congrArg List.getLast? hClosed
  simp only [List.getLast?_scanl, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.some.injEq] at hEnd
  rw [foldl_turn_scanl, zero_add] at hEnd
  clear hClosed
  cases ts using List.reverseRecOn with
  | nil => simp at hLen
  | append_singleton init r =>
    intro hBack
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hBack hEnd
    simp only [advanceTurn, turn_fold_heading, hBack, step_add_two, ← sub_eq_add_neg,
      sub_eq_zero] at hEnd
    rw [List.scanl_append, List.map_append] at hN
    have hN' := (List.nodup_append.mp hN).1
    cases init with
    | nil => simp at hLen
    | cons b rest =>
      rw [List.scanl_cons, List.map_cons, List.nodup_cons] at hN'
      apply hN'.1
      apply List.mem_of_getLast?
      simp only [List.getLast?_map, List.getLast?_scanl, Option.map_some]
      exact congrArg some hEnd

theorem normalize_final_heading (a h : Fin 4) (word : List (Fin 3))
    (hLast : word.foldl turn h ≠ a + 2) :
    word.foldl turn (-a + h) ≠ 2 := by
  have he := congrArg Prod.fst (advanceTurn_change_origin_heading word (-a) h 0 0)
  simp only [turn_fold_heading] at he
  rw [ne_eq, he, neg_add_eq_iff_eq_add]
  exact hLast

theorem normalize_displacement (a h : Fin 4) (word : List (Fin 3)) :
    completionDisplacement (-a + h) word = rotateGridPoint (-a) (completionDisplacement h word) := by
  have he := congrArg Prod.snd (advanceTurn_change_origin_heading word (-a) h 0 0)
  simp only [rotateGridPoint_zero, zero_add] at he
  exact he

theorem normalize_initial_target (a : Fin 4) : rotateGridPoint (-a) (-step a) = -step 0 := by
  fin_cases a <;> decide +kernel

/-- The terminal filter and displacement are in a frame where the first edge is east.
Acceptance only depends on the relative turns. -/
def closingCodes {S : Type*} (B : ContourMemoryAutomaton S) (m : ℕ) (h : Fin 4)
    (target : ℤ × ℤ) : Finset (List (Fin 3)) :=
  (B.accepted B.start m).filter fun w ↦ w.foldl turn h ≠ 2 ∧ completionDisplacement h w = target

/-- Two different checked automata may be used for the prefix and the closing block.
The empty prefix forces the target and heading for the short-perimeter calculation. -/
theorem directedPolygonCount_closingCodes {S T : Type*} (A : ContourMemoryAutomaton S)
    (B : ContourMemoryAutomaton T) (n m cap : ℕ)
    (hm₀ : 0 < m) (hm : m ≤ 2 * n + 3)
    (hCap : ∀ a : Fin 4, ∀ pre ∈ A.accepted A.start (2 * n + 3 - m),
      let st := pre.foldl advanceTurn (a, step a)
      (closingCodes B m (-a + st.1) (rotateGridPoint (-a) (-st.2))).card ≤ cap) :
    2 * (2 * n + 4) * elementaryPolygonCount n ≤
      (4 * cap) * (A.accepted A.start (2 * n + 3 - m)).card := by
  classical
  let src : Finset (PolygonWord n × Bool × Fin (2 * n + 4)) := Finset.univ
  let initials := (Finset.univ : Finset (Fin 4)) ×ˢ A.accepted A.start (2 * n + 3 - m)
  let st (p : Fin 4 × List (Fin 3)) := p.2.foldl advanceTurn (p.1, step p.1)
  let completions (p : Fin 4 × List (Fin 3)) : Finset (List (Fin 3)) :=
    closingCodes B m (-p.1 + (st p).1) (rotateGridPoint (-p.1) (-(st p).2))
  let code (x : Σ _ : Fin 4 × List (Fin 3), List (Fin 3)) : List (ℤ × ℤ) :=
    (((x.1.2 ++ x.2).scanl turn x.1.1).scanl (fun p d ↦ p + step d) 0)
  let image := (initials.sigma completions).image code
  let walk : PolygonWord n × Bool × Fin (2 * n + 4) → List (ℤ × ℤ) :=
    fun x ↦ List.ofFn (polygonDirectedTraversal n x) ++ [0]
  have hMaps : Set.MapsTo walk (↑src) (↑image) := by
    intro x _
    obtain ⟨a, pre, post, hp, hSimple, hD, hClose⟩ := polygonDirectedTraversal_simple_closure n x m hm
    have hAccepted := A.accepted_pre_of_closed n x (by omega) hClose
    rw [hp] at hAccepted
    refine Finset.mem_image.mpr ⟨⟨(a, pre), List.ofFn post⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hClose⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hAccepted⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · simpa only [List.length_ofFn] using B.accepts_simpleTurnBlock hSimple
      · apply normalize_final_heading
        have hl := polygon_last_heading n x hClose
        rw [List.foldl_append] at hl
        simpa only [st, turn_fold_heading] using hl
      · dsimp only [st]
        rw [normalize_displacement, hD]
  have hInjective : Function.Injective walk := by
    intro x y h
    exact polygonDirectedTraversal_injective n (List.ofFn_injective (List.append_cancel_right h))
  have hCard := (Finset.card_le_card_of_injOn walk hMaps hInjective.injOn).trans Finset.card_image_le
  have hSrc : src.card = 2 * (2 * n + 4) * elementaryPolygonCount n := by
    simp only [src, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_polygonWord]
    exact Nat.mul_comm _ _
  rw [← hSrc]
  calc
    _ ≤ _ := hCard
    _ = ∑ p ∈ initials, (completions p).card := Finset.card_sigma _ _
    _ ≤ ∑ _ ∈ initials, cap := Finset.sum_le_sum fun p hp ↦
      hCap p.1 p.2 (Finset.mem_product.mp hp).2
    _ = _ := by
      simp only [Finset.sum_const, smul_eq_mul, initials, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ring

theorem polygonCount_closingCodes {T : Type*} (B : ContourMemoryAutomaton T) (n cap : ℕ)
    (hCap : (closingCodes B (2 * n + 3) 0 (-step 0)).card ≤ cap) :
    (2 * n + 4) * elementaryPolygonCount n ≤ 2 * cap := by
  have h := directedPolygonCount_closingCodes B B n (2 * n + 3) cap (by omega) le_rfl (by
    intro a pre hp
    simp only [Nat.sub_self, ContourMemoryAutomaton.accepted, Finset.mem_singleton] at hp
    subst pre
    simpa only [List.foldl_nil, neg_add_cancel, normalize_initial_target] using hCap)
  simp only [Nat.sub_self, ContourMemoryAutomaton.accepted, Finset.card_singleton,
    mul_one, mul_assoc] at h
  omega

end PEPSProofs.ReadoutBorn
