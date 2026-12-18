import PEPSProofs.ReadoutContourCountFiniteDLongRootedClosure

/-! The closing block of a directed contour can be any prescribed
length. Its vertices are distinct, including its final visit to the
root, so an endpoint cap for simple walks can be used. -/

namespace PEPSProofs.ReadoutBorn

/-- A relative-turn block traverses each of its vertices once. -/
def simpleTurnBlock (heading : Fin 4) (word : List (Fin 3)) : Prop :=
  ((word.scanl advanceTurn (heading, (0 : ℤ × ℤ))).map Prod.snd).Nodup

instance (heading : Fin 4) (word : List (Fin 3)) : Decidable (simpleTurnBlock heading word) := by
  unfold simpleTurnBlock
  infer_instance

private theorem scanl_turn_translate (word : List (Fin 3)) (h : Fin 4) (p q : ℤ × ℤ) :
    word.scanl advanceTurn (h, p + q) =
      (word.scanl advanceTurn (h, q)).map (fun s ↦ (s.1, p + s.2)) := by
  induction word generalizing h q with
  | nil => simp
  | cons r word ih =>
    simp only [List.scanl_cons, List.map_cons, List.cons.injEq, true_and, advanceTurn]
    rw [add_assoc]
    exact ih (turn h r) (q + step (turn h r))

private theorem suffix_scanl {α β : Type*} (f : α → β → α) (init : α) (pre post : List β) :
    post.scanl f (pre.foldl f init) <:+ (pre ++ post).scanl f init := by
  induction pre generalizing init with
  | nil => exact List.suffix_rfl
  | cons a pre ih =>
    rw [List.cons_append, List.scanl_cons, List.foldl_cons]
    exact (ih (f init a)).trans (List.suffix_cons _ _)

theorem polygonDirected_relativeScan_nodup (n : ℕ)
    (x : PolygonWord n × Bool × Fin (2 * n + 4)) {a : Fin 4} {ts : List (Fin 3)}
    (hClosed : ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0) =
      List.ofFn (polygonDirectedTraversal n x) ++ [0]) :
    ((ts.scanl advanceTurn (a, step a)).map Prod.snd).Nodup := by
  let P := polygonDirectedTraversal n x
  have hInj : Function.Injective P :=
    (polygonCanonicalCoordinates x.1.property).rootedTraversal_injective x.2.1 x.2.2
  have hZero : P 0 = 0 :=
    (polygonCanonicalCoordinates x.1.property).rootedTraversal_zero x.2.1 x.2.2
  rw [← zero_add (step a), ← scanl_turn_points, hClosed]
  change (List.ofFn P ++ [0]).tail.Nodup
  rw [List.ofFn_succ, hZero, List.cons_append, List.tail_cons, List.nodup_append_comm]
  change ((0 : ℤ × ℤ) :: List.ofFn (fun i ↦ P i.succ)).Nodup
  rw [← hZero, ← List.ofFn_succ]
  exact List.nodup_ofFn.mpr hInj

/-- The last (m) turns are a simple walk whose displacement is forced
by the prefix. The initial heading is kept so closing turns are counted
with the correct nonreversal rule. -/
theorem polygonDirectedTraversal_simple_closure (n : ℕ)
    (x : PolygonWord n × Bool × Fin (2 * n + 4)) (m : ℕ) (hm : m ≤ 2 * n + 3) :
    ∃ a : Fin 4, ∃ pre : List (Fin 3), ∃ post : Fin m → Fin 3,
      pre.length = 2 * n + 3 - m ∧
      simpleTurnBlock (pre.foldl advanceTurn (a, step a)).1 (List.ofFn post) ∧
      completionDisplacement (pre.foldl advanceTurn (a, step a)).1 (List.ofFn post) =
        -(pre.foldl advanceTurn (a, step a)).2 ∧
      (((pre ++ List.ofFn post).scanl turn a).scanl (fun p d ↦ p + step d) 0) =
        List.ofFn (polygonDirectedTraversal n x) ++ [0] := by
  obtain ⟨a, ts, hLen, hClose⟩ := polygonDirectedTraversal_close n x
  let pre := ts.take (2 * n + 3 - m)
  let suffix := ts.drop (2 * n + 3 - m)
  have hs : suffix.length = m := by simp only [suffix, List.length_drop, hLen]; omega
  let post : Fin m → Fin 3 := fun i ↦ suffix.get (i.cast hs.symm)
  have hPost : List.ofFn post = suffix := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hs.symm
    · intro j hj hk
      simp only [List.getElem_ofFn, post]
      rfl
  have ht : pre ++ List.ofFn post = ts := by rw [hPost]; exact List.take_append_drop _ _
  have hPre : pre.length = 2 * n + 3 - m := by
    rw [List.length_take, hLen, min_eq_left (by omega)]
  have hC : (((pre ++ List.ofFn post).scanl turn a).scanl (fun p d ↦ p + step d) 0) =
      List.ofFn (polygonDirectedTraversal n x) ++ [0] := ht ▸ hClose
  let st := pre.foldl advanceTurn (a, step a)
  have hSuffixN : (((List.ofFn post).scanl advanceTurn st).map Prod.snd).Nodup := by
    have hS : (List.ofFn post).scanl advanceTurn st <:+
        (pre ++ List.ofFn post).scanl advanceTurn (a, step a) := suffix_scanl _ _ _ _
    exact (polygonDirected_relativeScan_nodup n x hC).sublist (hS.map Prod.snd).sublist
  have hTranslate : (st.1, st.2 + 0) = st := by simp
  have hSimple : simpleTurnBlock st.1 (List.ofFn post) := by
    rw [← hTranslate, scanl_turn_translate, List.map_map] at hSuffixN
    change (((List.ofFn post).scanl advanceTurn (st.1, 0)).map (fun s ↦ st.2 + s.2)).Nodup at hSuffixN
    have hMap : ((((List.ofFn post).scanl advanceTurn (st.1, 0)).map Prod.snd).map
        (fun p ↦ st.2 + p)).Nodup := by
      rw [List.map_map]
      exact hSuffixN
    exact List.Nodup.of_map (fun p ↦ st.2 + p) hMap
  have hD : completionDisplacement st.1 (List.ofFn post) = -st.2 := by
    have hEnd := congrArg List.getLast? hC
    simp only [List.getLast?_scanl, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at hEnd
    rw [foldl_turn_scanl, zero_add, List.foldl_append] at hEnd
    change ((List.ofFn post).foldl advanceTurn st).2 = 0 at hEnd
    rw [← hTranslate, advanceTurn_translate] at hEnd
    change st.2 + completionDisplacement st.1 (List.ofFn post) = 0 at hEnd
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hEnd)
  exact ⟨a, pre, post, hPre, hSimple, hD, hC⟩

/-- The simple-turn words ending at the specified displacement. -/
def simpleTurnCompletions (m : ℕ) (heading : Fin 4) (target : ℤ × ℤ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter fun word ↦ simpleTurnBlock heading (List.ofFn word) ∧
    completionDisplacement heading (List.ofFn word) = target

namespace ContourMemoryAutomaton

open scoped BigOperators

variable {State : Type*} (A : ContourMemoryAutomaton State)

theorem accepted_pre_of_closed (n : ℕ) (x : PolygonWord n × Bool × Fin (2 * n + 4))
    {a : Fin 4} {pre post : List (Fin 3)} (hLen : pre.length ≤ 2 * n + 2)
    (hClose : (((pre ++ post).scanl turn a).scanl (fun p d ↦ p + step d) 0) =
        List.ofFn (polygonDirectedTraversal n x) ++ [0]) :
    pre ∈ A.accepted A.start pre.length := by
  have hDirs : pre.scanl turn a <+: (pre ++ post).scanl turn a := by
    rw [List.scanl_append]
    exact List.prefix_append _ _
  obtain ⟨rest, hDir⟩ := hDirs
  have hFull : (pre.scanl turn a).scanl (fun p d ↦ p + step d) (0 : ℤ × ℤ) <+:
      List.ofFn (polygonDirectedTraversal n x) ++ [0] := by
    rw [← hClose, ← hDir, List.scanl_append]
    exact List.prefix_append _ _
  have hOpen : (pre.scanl turn a).scanl (fun p d ↦ p + step d) (0 : ℤ × ℤ) <+:
      List.ofFn (polygonDirectedTraversal n x) :=
    List.prefix_of_prefix_length_le hFull (List.prefix_append _ _) (by
      simp only [List.length_scanl, List.length_ofFn]
      omega)
  have hn := List.nodup_ofFn.mpr
    ((polygonCanonicalCoordinates x.1.property).rootedTraversal_injective x.2.1 x.2.2)
  exact A.accepts_simpleWalk (hn.sublist hOpen.sublist)

/-- Any certified cap for (m) simple closing turns may be combined
with the exact (2ell) rooted factor and a checked prefix automaton. -/
theorem directedPolygonCount_le_accepted_card_with_simple_completion (n m cap : ℕ)
    (hm₀ : 0 < m) (hm : m ≤ 2 * n + 3)
    (hCap : ∀ heading target, (simpleTurnCompletions m heading target).card ≤ cap) :
    2 * (2 * n + 4) * elementaryPolygonCount n ≤
      (4 * cap) * (A.accepted A.start (2 * n + 3 - m)).card := by
  classical
  let src : Finset (PolygonWord n × Bool × Fin (2 * n + 4)) := Finset.univ
  let initials := (Finset.univ : Finset (Fin 4)) ×ˢ A.accepted A.start (2 * n + 3 - m)
  let st (p : Fin 4 × List (Fin 3)) := p.2.foldl advanceTurn (p.1, step p.1)
  let completions (p : Fin 4 × List (Fin 3)) : Finset (Fin m → Fin 3) :=
    simpleTurnCompletions m (st p).1 (-(st p).2)
  let code (x : Σ _ : Fin 4 × List (Fin 3), Fin m → Fin 3) : List (ℤ × ℤ) :=
    (((x.1.2 ++ List.ofFn x.2).scanl turn x.1.1).scanl (fun p d ↦ p + step d) 0)
  let image := (initials.sigma completions).image code
  let walk : PolygonWord n × Bool × Fin (2 * n + 4) → List (ℤ × ℤ) :=
    fun x ↦ List.ofFn (polygonDirectedTraversal n x) ++ [0]
  have hMaps : Set.MapsTo walk (↑src) (↑image) := by
    intro x _
    obtain ⟨a, pre, post, hp, hSimple, hD, hClose⟩ := polygonDirectedTraversal_simple_closure n x m hm
    have hAccepted := A.accepted_pre_of_closed n x (by omega) hClose
    rw [hp] at hAccepted
    refine Finset.mem_image.mpr ⟨⟨(a, pre), post⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hClose⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hAccepted⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSimple, hD⟩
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
    _ ≤ ∑ _ ∈ initials, cap := Finset.sum_le_sum fun p _ ↦ hCap (st p).1 (-(st p).2)
    _ = _ := by
      simp only [Finset.sum_const, smul_eq_mul, initials, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ring

end ContourMemoryAutomaton

end PEPSProofs.ReadoutBorn
