import PEPSProofs.ReadoutContourCountFiniteDLongRootings
import Mathlib.Data.Sym.Sym2

/-! An undirected edge set and the first directed edge determine a
simple cyclic traversal. This makes the contour words inject into the
edge configurations of a finite box. -/

namespace PEPSProofs.ReadoutBorn

/-- The edges between consecutive cyclic vertices, with no choice of
orientation in the edge labels. -/
def cyclicEdges {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    (f : Fin m → α) : Finset (Sym2 α) :=
  Finset.univ.image fun i => s(f i, f (i + 1))

/-- Starting from the same directed edge, two simple traversals with the
same cyclic edge set agree at every position. -/
theorem cyclicVertices_eq_of_cyclicEdges {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) {f g : Fin m → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hEdges : cyclicEdges f = cyclicEdges g) (hZero : f 0 = g 0) (hOne : f 1 = g 1) : f = g := by
  have hConsecutive (k : ℕ) (hk : k + 1 < m) :
      (⟨k, by omega⟩ : Fin m) + 1 = ⟨k + 1, hk⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    exact Nat.mod_eq_of_lt hk
  have hTogether (k : ℕ) (hk : k + 1 < m) :
      f ⟨k, by omega⟩ = g ⟨k, by omega⟩ ∧ f ⟨k + 1, hk⟩ = g ⟨k + 1, hk⟩ := by
    induction k with
    | zero =>
      have hOne' : (⟨1, hk⟩ : Fin m) = 1 := Fin.ext (Nat.mod_eq_of_lt hk).symm
      exact ⟨hZero, by simpa only [hOne'] using hOne⟩
    | succ k ih =>
      let prev : Fin m := ⟨k, by omega⟩
      let here : Fin m := ⟨k + 1, by omega⟩
      let next : Fin m := ⟨k + 2, hk⟩
      have hPrev : prev + 1 = here := hConsecutive k (by omega)
      have hNext : here + 1 = next := hConsecutive (k + 1) hk
      obtain ⟨hP, hH⟩ : f prev = g prev ∧ f here = g here := ih (by omega)
      refine ⟨hH, ?_⟩
      have hMem : s(f here, f next) ∈ cyclicEdges g := by
        rw [← hEdges, ← hNext]
        exact Finset.mem_image.mpr ⟨here, Finset.mem_univ _, rfl⟩
      obtain ⟨j, _, hJ⟩ := Finset.mem_image.mp hMem
      rcases Sym2.eq_iff.mp hJ with h | h
      · have hIdx : j = here := hg (h.1.trans hH)
        simpa only [hIdx, hNext] using h.2.symm
      · have hIdx : j + 1 = prev + 1 := hg (h.2.trans hH) |>.trans hPrev.symm
        have hJP : j = prev := add_right_cancel hIdx
        have hDup : f next = f prev := h.1.symm.trans (hJP ▸ hP.symm)
        have hWrong := congrArg Fin.val (hf hDup)
        change k + 2 = k at hWrong
        omega
  funext i
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    simpa only [hi] using hZero
  · let k := i.val - 1
    have hK : k + 1 = i.val := by omega
    have hki : k + 1 < m := hK ▸ i.isLt
    have hi : (⟨k + 1, hki⟩ : Fin m) = i := Fin.ext hK
    simpa only [hi] using (hTogether k hki).2

private theorem cyclicEdge_injective {α : Type*} {m : ℕ} [NeZero m]
    (hm : 2 < m) {f : Fin m → α} (hf : Function.Injective f) :
    Function.Injective (fun i => s(f i, f (i + 1))) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h
  · exact hf h.1
  · have hij : i = j + 1 := hf h.1
    have hji : i + 1 = j := hf h.2
    have hAdd : j + (1 + 1) = j := by rw [← add_assoc, ← hij, hji]
    have hTwo : (1 : Fin m) + 1 = 0 := add_left_cancel (hAdd.trans (add_zero j).symm)
    have hVal : ((1 : Fin m) + 1).val = 2 := by
      rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
      exact Nat.mod_eq_of_lt hm
    have hFalse : (2 : ℕ) = 0 := hVal.symm.trans (congrArg Fin.val hTwo)
    omega

/-- A simple cyclic traversal of length at least three uses one distinct
undirected edge at each position. -/
theorem card_cyclicEdges {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    (hm : 2 < m) {f : Fin m → α} (hf : Function.Injective f) : (cyclicEdges f).card = m := by
  rw [cyclicEdges, Finset.card_image_of_injective _ (cyclicEdge_injective hm hf),
    Finset.card_univ, Fintype.card_fin]

/-- The only two edges of the traversal incident to a visited vertex
are the preceding and following edges. -/
theorem cyclicEdges_incident {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Fin m → α} (hf : Function.Injective f) (i : Fin m) :
    {e ∈ cyclicEdges f | f i ∈ e} = {s(f (i - 1), f i), s(f i, f (i + 1))} := by
  have hPrev : i - 1 + 1 = i := sub_add_cancel i 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, cyclicEdges,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, rfl⟩, hInc⟩
    rcases Sym2.mem_iff.mp hInc with h | h
    · right
      rw [hf h]
    · left
      have hIdx : j = i - 1 := add_right_cancel ((hf h).symm.trans hPrev.symm)
      rw [hIdx, hPrev]
  · rintro (rfl | rfl)
    · exact ⟨⟨i - 1, by rw [hPrev]⟩, Sym2.mem_mk_right _ _⟩
    · exact ⟨⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- Consecutive canonical corners, including the closing pair, differ
by a unit lattice step. -/
theorem polygonCornerAt_unit_step {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w)
    (i : Fin (k + 2)) : ∃ d : Fin 4, polygonCornerAt w (i + 1) = polygonCornerAt w i + step d := by
  by_cases h : i.val + 1 < k + 2
  · have hSucc : i + 1 = ⟨i.val + 1, h⟩ := Fin.ext (Fin.val_add_one_of_lt' h)
    rw [hSucc]
    let dirs := (List.ofFn w).scanl turn 0
    have hIndex : i.val < dirs.length := by simp [dirs]; omega
    refine ⟨dirs[i.val], ?_⟩
    simp only [polygonCornerAt, polygonCorners, List.getElem_succ_scanl, dirs]
  · have hi : i = (-1 : Fin (k + 2)) := by
      rw [show (-1 : Fin (k + 2)) = Fin.last (k + 1) from
        neg_eq_iff_eq_neg.mpr (Fin.neg_last _).symm]
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    refine ⟨3, ?_⟩
    rw [hi, neg_add_cancel, polygonCornerAt_zero, polygonCornerAt_neg_one hw]
    decide +kernel

/-- A canonical polygon word is determined by its undirected lattice
edges. The origin and first east edge fix its traversal. -/
theorem polygonWords_eq_of_cyclicEdges {k : ℕ} {u v : Fin k → Fin 3}
    (hu : isPolygon u) (hv : isPolygon v)
    (hEdges : cyclicEdges (polygonCornerAt u) = cyclicEdges (polygonCornerAt v)) : u = v := by
  apply polygonCornerAt_injective
  exact cyclicVertices_eq_of_cyclicEdges (by omega)
    (fun i j h => List.Nodup.getElem_inj_iff (polygonCorners_nodup hu) |>.mp h |> Fin.ext)
    (fun i j h => List.Nodup.getElem_inj_iff (polygonCorners_nodup hv) |>.mp h |> Fin.ext)
    hEdges ((polygonCornerAt_zero u).trans (polygonCornerAt_zero v).symm)
    ((polygonCornerAt_one u).trans (polygonCornerAt_one v).symm)

end PEPSProofs.ReadoutBorn
