import PEPSProofs.ReadoutContourCountFiniteDLongRootedPaths
import PEPSProofs.ReadoutContourCountFiniteDLongCompletion

/-! Close each rooted lattice traversal and spend the checked endpoint
bound on its last eight turns. The closing edge determines the endpoint
of the suffix independently of the original canonical starting point. -/

namespace PEPSProofs.ReadoutBorn

private theorem getLast_eq_foldl_scanl {α β : Type*} (f : α → β → α) (a : α) (xs : List β) :
    (xs.scanl f a).getLast? = some (xs.foldl f a) :=
  List.getLast?_scanl

/-- Add the closing edge to a nonreversing encoding of the traversed
vertices. The last edge cannot reverse the preceding one by simplicity. -/
theorem polygonDirectedTraversal_close (n : ℕ)
    (x : PolygonWord n × Bool × Fin (2 * n + 4)) :
    ∃ a : Fin 4, ∃ ts : List (Fin 3), ts.length = 2 * n + 3 ∧
      ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0) =
        List.ofFn (polygonDirectedTraversal n x) ++ [0] := by
  let P := polygonDirectedTraversal n x
  obtain ⟨a, ts, ht, hOpen⟩ := polygonDirectedTraversal_encode n x
  change ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0) = List.ofFn P at hOpen
  let f := fun (p : ℤ × ℤ) d ↦ p + step d
  let ds := ts.scanl turn a
  have hds : ds.length = 2 * n + 3 := by simp [ds, ht]
  let dLast := ds.getLast List.scanl_ne_nil
  let iLast : Fin (2 * n + 4) := Fin.last _
  let iPrev : Fin (2 * n + 4) := ⟨2 * n + 2, by omega⟩
  have hP0 : P 0 = 0 :=
    (polygonCanonicalCoordinates x.1.property).rootedTraversal_zero x.2.1 x.2.2
  have hLast0 : iLast + 1 = 0 := by
    change Fin.last (2 * n + 3) + 1 = 0
    rw [← Fin.neg_last, add_neg_cancel]
  obtain ⟨d, hd⟩ := polygonDirectedTraversal_succ_sub n x iLast
  change P (iLast + 1) - P iLast = step d at hd
  rw [hLast0, hP0] at hd
  have hPrevStep : P iLast = P iPrev + step dLast := by
    have hScan : 2 * n + 2 + 1 < (ds.scanl f 0).length := by simp [hds]
    have hEqual := List.getElem_succ_scanl (f := f) hScan
    have hGetLast : dLast = ds[2 * n + 2]'(by omega) := by
      have hf := List.getLast_eq_getElem (l := ds) List.scanl_ne_nil
      have hSub : ds.length - 1 = 2 * n + 2 := by omega
      simpa only [hSub] using hf
    have hAt (j : ℕ) (hj : j < (ds.scanl f 0).length) :
        (ds.scanl f 0)[j] = P ⟨j, by rw [List.length_scanl, hds] at hj; omega⟩ := by
      have hEq : ds.scanl f 0 = List.ofFn P := hOpen
      have hGet := congrArg (fun l : List (ℤ × ℤ) ↦ l[j]?) hEq
      have hLt : j < (List.ofFn P).length := by rw [← hEq]; exact hj
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hLt, List.getElem_ofFn] at hGet
      exact Option.some.inj hGet
    rw [hAt, hAt, ← hGetLast] at hEqual
    exact hEqual
  have hNoBack : d ≠ dLast + 2 := by
    intro hBack
    rw [hBack, step_add_two, zero_sub, neg_inj] at hd
    have hv : P iPrev = P 0 := by
      have he := congrArg (· - step dLast) (hPrevStep.symm.trans hd)
      simpa only [hP0, add_sub_cancel_right, sub_self] using he
    have hi := congrArg Fin.val (((polygonCanonicalCoordinates x.1.property).rootedTraversal_injective x.2.1 x.2.2)
      (show P iPrev = P 0 from hv))
    change 2 * n + 2 = 0 at hi
    omega
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, turn dLast r = d := by
    have hx : ∀ a b : Fin 4, b ≠ a + 2 → ∃ r : Fin 3, turn a r = b := by decide +kernel
    exact hx dLast d hNoBack
  refine ⟨a, ts ++ [r], by simp [ht], ?_⟩
  have hDir : (ts ++ [r]).scanl turn a = ds ++ [d] := by
    rw [List.scanl_append]
    simp only [List.scanl_singleton, List.tail_cons]
    have hD : ts.foldl turn a = dLast := (List.getLast_scanl List.scanl_ne_nil).symm
    rw [hD, hr]
  rw [hDir, List.scanl_append]
  simp only [List.scanl_singleton, List.tail_cons]
  change ds.scanl f 0 ++ [f (ds.foldl f 0) d] = List.ofFn P ++ [0]
  rw [show ds.scanl f 0 = List.ofFn P from hOpen]
  congr 2
  have hEnd : ds.foldl f 0 = P iLast := by
    have he := getLast_eq_foldl_scanl f 0 ds
    rw [show ds.scanl f 0 = List.ofFn P from hOpen] at he
    rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn_succ] at he
    exact (Option.some.inj he).symm
  rw [hEnd]
  change P iLast + step d = 0
  rw [← hd, zero_sub, add_neg_cancel]

private def rootedTurnState (a : Fin 4) (pre : List (Fin 3)) : Fin 4 × (ℤ × ℤ) :=
  pre.foldl advanceTurn (a, step a)

private theorem scanl_prefix {α β : Type*} (f : α → β → α) (s : α)
    {pre word : List β} (h : pre <+: word) : pre.scanl f s <+: word.scanl f s := by
  obtain ⟨post, rfl⟩ := h
  rw [List.scanl_append]
  exact List.prefix_append _ _

private theorem completion_displacement_of_closed {a : Fin 4} {pre post : List (Fin 3)}
    {vertices : List (ℤ × ℤ)}
    (h : (((pre ++ post).scanl turn a).scanl (fun p d ↦ p + step d) 0) = vertices ++ [0]) :
    completionDisplacement (rootedTurnState a pre).1 post = -(rootedTurnState a pre).2 := by
  have hEnd := congrArg List.getLast? h
  simp only [List.getLast?_scanl, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.some.injEq] at hEnd
  rw [foldl_turn_scanl, zero_add, List.foldl_append] at hEnd
  change (post.foldl advanceTurn (rootedTurnState a pre)).2 = 0 at hEnd
  have hPos : ((rootedTurnState a pre).1, (rootedTurnState a pre).2 + 0) =
      rootedTurnState a pre := by simp
  rw [← hPos, advanceTurn_translate] at hEnd
  change (rootedTurnState a pre).2 + completionDisplacement (rootedTurnState a pre).1 post = 0 at hEnd
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hEnd)

namespace ContourMemoryAutomaton

open scoped BigOperators

variable {State : Type*} (A : ContourMemoryAutomaton State)

private theorem polygonDirectedTraversal_split (n : ℕ)
    (x : PolygonWord (n + 3) × Bool × Fin (2 * (n + 3) + 4)) :
    ∃ a : Fin 4, ∃ pre : List (Fin 3), ∃ post : Fin 8 → Fin 3,
      pre ∈ A.accepted A.start (2 * n + 1) ∧
      completionDisplacement (rootedTurnState a pre).1 (List.ofFn post) = -(rootedTurnState a pre).2 ∧
      (((pre ++ List.ofFn post).scanl turn a).scanl (fun p d ↦ p + step d) 0) =
        List.ofFn (polygonDirectedTraversal (n + 3) x) ++ [0] := by
  obtain ⟨a, ts, hLen, hClose⟩ := polygonDirectedTraversal_close (n + 3) x
  let pre := ts.take (2 * n + 1)
  let suffix := ts.drop (2 * n + 1)
  have hs : suffix.length = 8 := by
    simp only [suffix, List.length_drop, hLen]
    omega
  let post : Fin 8 → Fin 3 := fun i ↦ suffix.get (i.cast hs.symm)
  have hPost : List.ofFn post = suffix := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hs.symm
    · intro j hj hk
      simp only [List.getElem_ofFn, post]
      rfl
  have ht : pre ++ List.ofFn post = ts := by
    rw [hPost]
    exact List.take_append_drop _ _
  have hp : pre.length = 2 * n + 1 := by
    rw [List.length_take, hLen, min_eq_left (by omega)]
  have hInitial : (pre.scanl turn a).scanl (fun p d ↦ p + step d) (0 : ℤ × ℤ) <+:
      List.ofFn (polygonDirectedTraversal (n + 3) x) ++ [0] := by
    rw [← hClose]
    exact scanl_prefix _ _ (scanl_prefix _ _ (List.take_prefix _ _))
  have hI : (pre.scanl turn a).scanl (fun p d ↦ p + step d) (0 : ℤ × ℤ) <+:
      List.ofFn (polygonDirectedTraversal (n + 3) x) :=
    List.prefix_of_prefix_length_le hInitial (List.prefix_append _ _) (by
      simp only [List.length_scanl, hp, List.length_ofFn]
      omega)
  have hVertices : (List.ofFn (polygonDirectedTraversal (n + 3) x)).Nodup := by
    rw [List.nodup_ofFn]
    exact (polygonCanonicalCoordinates x.1.property).rootedTraversal_injective x.2.1 x.2.2
  have hAccepted := A.accepts_simpleWalk (hVertices.sublist hI.sublist)
  rw [hp] at hAccepted
  have hC : (((pre ++ List.ofFn post).scanl turn a).scanl (fun p d ↦ p + step d) 0) =
      List.ofFn (polygonDirectedTraversal (n + 3) x) ++ [0] := ht ▸ hClose
  exact ⟨a, pre, post, hAccepted, completion_displacement_of_closed hC, hC⟩

/-- The exact root count and the checked completion cap hold simultaneously.
The accepted prefix excludes all eight closing turns. -/
theorem directedPolygonCount_le_accepted_card_with_completion (n : ℕ) :
    2 * (2 * (n + 3) + 4) * elementaryPolygonCount (n + 3) ≤
      (4 * 234) * (A.accepted A.start (2 * n + 1)).card := by
  classical
  let src : Finset (PolygonWord (n + 3) × Bool × Fin (2 * (n + 3) + 4)) := Finset.univ
  let initials := (Finset.univ : Finset (Fin 4)) ×ˢ A.accepted A.start (2 * n + 1)
  let completions (p : Fin 4 × List (Fin 3)) : Finset (Fin 8 → Fin 3) :=
    Finset.univ.filter fun q ↦
      completionDisplacement (rootedTurnState p.1 p.2).1 (List.ofFn q) = -(rootedTurnState p.1 p.2).2
  let code (x : Σ _ : Fin 4 × List (Fin 3), Fin 8 → Fin 3) : List (ℤ × ℤ) :=
    (((x.1.2 ++ List.ofFn x.2).scanl turn x.1.1).scanl (fun p d ↦ p + step d) 0)
  let image := (initials.sigma completions).image code
  let walk : PolygonWord (n + 3) × Bool × Fin (2 * (n + 3) + 4) → List (ℤ × ℤ) :=
    fun x ↦ List.ofFn (polygonDirectedTraversal (n + 3) x) ++ [0]
  have hMaps : Set.MapsTo walk (↑src) (↑image) := by
    intro x _
    obtain ⟨a, pre, post, hAccepted, hD, hC⟩ := A.polygonDirectedTraversal_split n x
    refine Finset.mem_image.mpr ⟨⟨(a, pre), post⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hC⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hAccepted⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩
  have hInjective : Function.Injective walk := by
    intro x y h
    exact (polygonDirectedTraversal_injective (n + 3)) (List.ofFn_injective (List.append_cancel_right h))
  have hCard := (Finset.card_le_card_of_injOn walk hMaps hInjective.injOn).trans Finset.card_image_le
  have hSrc : src.card = 2 * (2 * (n + 3) + 4) * elementaryPolygonCount (n + 3) := by
    simp only [src, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_polygonWord]
    exact Nat.mul_comm _ _
  rw [← hSrc]
  calc
    _ ≤ _ := hCard
    _ = ∑ p ∈ initials, (completions p).card := Finset.card_sigma _ _
    _ ≤ ∑ _ ∈ initials, (234 : ℕ) := Finset.sum_le_sum fun p _ ↦ eightTurnCompletionCard_le _ _
    _ = _ := by
      simp only [Finset.sum_const, smul_eq_mul, initials, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ring

/-- The closed, directed bound divides the coefficient by the actual
perimeter and pays the eight-turn endpoint bound only once. -/
theorem elementaryPolygonCount_le_rooted_with_completion (weight : State → ℝ) {rate : ℝ}
    (hRate : 0 ≤ rate) (hWeight : ∀ s, 1 ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s) (n : ℕ) :
    (elementaryPolygonCount (n + 3) : ℝ) ≤
      (2 * 234) * weight A.start * rate ^ (2 * n + 1) / (2 * (n : ℝ) + 10) := by
  have hCard : 2 * (2 * ((n : ℝ) + 3) + 4) * (elementaryPolygonCount (n + 3) : ℝ) ≤
      (4 * 234) * (A.accepted A.start (2 * n + 1)).card := by
    exact_mod_cast A.directedPolygonCount_le_accepted_card_with_completion n
  have hCount := A.accepted_card_le weight hRate hWeight hRow (2 * n + 1) A.start
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hCard, hCount]

end ContourMemoryAutomaton

end PEPSProofs.ReadoutBorn
