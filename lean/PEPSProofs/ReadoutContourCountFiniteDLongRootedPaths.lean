import PEPSProofs.ReadoutContourCountFiniteDLongRootings
import PEPSProofs.ReadoutContourCountFiniteDLongAutomaton

/-! Every directed rooting of an elementary polygon gives an open
self-avoiding walk with one fewer edge than the polygon's perimeter. -/

namespace PEPSProofs.ReadoutBorn

theorem step_add_two (d : Fin 4) : step (d + 2) = -step d := by
  have h : ∀ d : Fin 4, step (d + 2) = -step d := by decide +kernel
  exact h d

theorem polygonCornerAt_succ_sub {k : ℕ} {word : Fin k → Fin 3} (hw : isPolygon word)
    (i : Fin (k + 2)) : ∃ d : Fin 4, polygonCornerAt word (i + 1) - polygonCornerAt word i = step d := by
  by_cases hi : i.val + 1 < k + 2
  · have ha := Fin.val_add_one_of_lt' hi
    let ds := (List.ofFn word).scanl turn 0
    have hd : i.val < ds.length := by simp [ds]; omega
    refine ⟨ds[i.val], ?_⟩
    unfold polygonCornerAt polygonCorners
    simp only [ha, List.getElem_succ_scanl]
    exact add_sub_cancel_left _ _
  · have hLast : i = Fin.last (k + 1) := Fin.ext (by
      have hi' := i.isLt
      simp only [Fin.val_last]
      omega)
    have hi' : i = (-1 : Fin (k + 2)) := by rw [hLast, ← Fin.neg_last, neg_neg]
    refine ⟨3, ?_⟩
    rw [hi', neg_add_cancel, polygonCornerAt_zero, polygonCornerAt_neg_one hw]
    decide +kernel

theorem polygonDirectedTraversal_succ_sub (n : ℕ) (x : PolygonWord n × Bool × Fin (2 * n + 4))
    (i : Fin (2 * n + 4)) :
    ∃ d : Fin 4, polygonDirectedTraversal n x (i + 1) - polygonDirectedTraversal n x i = step d := by
  rcases x with ⟨w, reverse, root⟩
  let index := CanonicalContourCoordinates.reindex (q := 2 * n + 3) reverse root
  have hdiff : polygonDirectedTraversal n (w, reverse, root) (i + 1) -
      polygonDirectedTraversal n (w, reverse, root) i =
        polygonCornerAt w.val (index (i + 1)) - polygonCornerAt w.val (index i) := by
    unfold polygonDirectedTraversal CanonicalContourCoordinates.rootedTraversal
    change (polygonCornerAt w.val (index (i + 1)) - polygonCornerAt w.val root) -
      (polygonCornerAt w.val (index i) - polygonCornerAt w.val root) = _
    abel
  rw [hdiff]
  cases reverse with
  | false =>
    have hIndex : index (i + 1) = index i + 1 := by
      simp [index, CanonicalContourCoordinates.reindex, add_assoc]
    rw [hIndex]
    exact polygonCornerAt_succ_sub w.property (index i)
  | true =>
    have hIndex : index (i + 1) + 1 = index i := by
      simp only [index, CanonicalContourCoordinates.reindex, ite_true]
      abel
    obtain ⟨d, hd⟩ := polygonCornerAt_succ_sub w.property (index (i + 1))
    rw [hIndex] at hd
    refine ⟨d + 2, ?_⟩
    rw [step_add_two, ← hd, neg_sub]

private theorem turn_surjective_next' (a b : Fin 4) (h : b ≠ a + 2) :
    ∃ r : Fin 3, turn a r = b := by
  have ht : ∀ a b : Fin 4, b ≠ a + 2 → ∃ r : Fin 3, turn a r = b := by decide +kernel
  exact ht a b h

private theorem encode_turn_chain {a : Fin 4} (ds : List (Fin 4))
    (h : (a :: ds).IsChain (fun x y ↦ y ≠ x + 2)) :
    ∃ ts : List (Fin 3), ts.length = ds.length ∧ ts.scanl turn a = a :: ds := by
  induction ds generalizing a with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b ds ih =>
    obtain ⟨hne, htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨r, hr⟩ := turn_surjective_next' a b hne
    obtain ⟨rs, hlen, heq⟩ := ih htail
    exact ⟨r :: rs, by simp [hlen], by simp [hr, heq]⟩

private theorem scan_ofFn_directions {k : ℕ} (P : Fin (k + 2) → ℤ × ℤ) (d : Fin (k + 1) → Fin 4)
    (h : ∀ i, P i.succ - P i.castSucc = step (d i)) :
    ((List.ofFn d).scanl (fun p a ↦ p + step a) (P 0)) = List.ofFn P := by
  apply List.ext_getElem
  · simp [Nat.add_assoc]
  intro i hScan hPath
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.getElem_succ_scanl hScan, ih (by omega) (by omega)]
    simp only [List.getElem_ofFn]
    have hi : i < k + 1 := by simpa using hScan
    have e := h ⟨i, hi⟩
    have hh : P ⟨i + 1, by simpa using hPath⟩ - P ⟨i, by omega⟩ = step (d ⟨i, hi⟩) := e
    rw [← hh]
    abel

theorem latticeTraversal_encode {k : ℕ} {P : Fin (k + 2) → ℤ × ℤ}
    (hSimple : Function.Injective P) (hZero : P 0 = 0)
    (hEdge : ∀ i : Fin (k + 1), ∃ d, P i.succ - P i.castSucc = step d) :
    ∃ a : Fin 4, ∃ ts : List (Fin 3), ts.length = k ∧
      ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0) = List.ofFn P := by
  choose d hd using hEdge
  have hChain : (List.ofFn d).IsChain (fun x y ↦ y ≠ x + 2) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_ofFn]
    intro he
    have hi' : i + 1 < k + 1 := by simpa using hi
    let a : Fin (k + 1) := ⟨i, by omega⟩
    let b : Fin (k + 1) := ⟨i + 1, hi'⟩
    have he' : d b = d a + 2 := he
    have hab : b.castSucc = a.succ := rfl
    have hTwo : P b.succ - P a.castSucc = 0 := calc
      _ = (P b.succ - P b.castSucc) + (P a.succ - P a.castSucc) := by rw [hab]; abel
      _ = _ := by rw [hd b, hd a, he', step_add_two, neg_add_cancel]
    have hf := congrArg Fin.val (hSimple (sub_eq_zero.mp hTwo))
    change i + 1 + 1 = i at hf
    omega
  have hLen : (List.ofFn d).length = k + 1 := List.length_ofFn
  obtain ⟨a, ds, hdShape⟩ : ∃ a ds, List.ofFn d = a :: ds := by
    cases he : List.ofFn d with
    | nil =>
      have hm := congrArg List.length he
      simp at hm
    | cons a ds => exact ⟨a, ds, rfl⟩
  rw [hdShape] at hChain hLen
  obtain ⟨ts, hts, hScan⟩ := encode_turn_chain ds hChain
  refine ⟨a, ts, by simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen; omega, ?_⟩
  rw [hScan, ← hdShape, ← hZero]
  exact scan_ofFn_directions P d hd

theorem polygonDirectedTraversal_encode (n : ℕ)
    (x : PolygonWord n × Bool × Fin (2 * n + 4)) :
    ∃ a : Fin 4, ∃ ts : List (Fin 3), ts.length = 2 * n + 2 ∧
      ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0) =
        List.ofFn (polygonDirectedTraversal n x) := by
  apply latticeTraversal_encode
  · exact (polygonCanonicalCoordinates x.1.property).rootedTraversal_injective x.2.1 x.2.2
  · exact (polygonCanonicalCoordinates x.1.property).rootedTraversal_zero x.2.1 x.2.2
  · intro i
    have hj : i.castSucc + (1 : Fin (2 * n + 4)) = i.succ := Fin.ext (by
      have hi := i.isLt
      exact Fin.val_add_one_of_lt' (by simpa using Nat.add_lt_add_right hi 1))
    rw [← hj]
    exact polygonDirectedTraversal_succ_sub n x i.castSucc


namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

/-- Removing the closing edge from each directed rooting gives an
accepted turn word with one of four headings. -/
theorem directedPolygonCount_le_accepted_card (n : ℕ) :
    2 * (2 * n + 4) * elementaryPolygonCount n ≤ 4 * (A.accepted A.start (2 * n + 2)).card := by
  classical
  let code : Fin 4 × List (Fin 3) → List (ℤ × ℤ) := fun x ↦
    (x.2.scanl turn x.1).scanl (fun p d ↦ p + step d) 0
  let src : Finset (PolygonWord n × Bool × Fin (2 * n + 4)) := Finset.univ
  let dst := (Finset.univ : Finset (Fin 4)) ×ˢ A.accepted A.start (2 * n + 2)
  have hMaps : Set.MapsTo (fun x ↦ List.ofFn (polygonDirectedTraversal n x))
      (↑src : Set (PolygonWord n × Bool × Fin (2 * n + 4))) (↑(dst.image code) : Set (List (ℤ × ℤ))) := by
    intro x _
    obtain ⟨a, ts, hLen, hSeq⟩ := polygonDirectedTraversal_encode n x
    have hN : ((ts.scanl turn a).scanl (fun p d ↦ p + step d) 0).Nodup := by
      rw [hSeq, List.nodup_ofFn]
      exact (polygonCanonicalCoordinates x.1.property).rootedTraversal_injective x.2.1 x.2.2
    have hT := A.accepts_simpleWalk hN
    rw [hLen] at hT
    exact Finset.mem_image.mpr ⟨(a, ts), Finset.mem_product.mpr ⟨Finset.mem_univ _, hT⟩, hSeq⟩
  have hCard := (Finset.card_le_card_of_injOn _ hMaps
    (List.ofFn_injective.comp (polygonDirectedTraversal_injective n)).injOn).trans Finset.card_image_le
  have hs : src.card = 2 * (2 * n + 4) * elementaryPolygonCount n := by
    simp only [src, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_polygonWord]
    exact Nat.mul_comm _ _
  rwa [hs, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hCard

/-- The rooted entropy bound keeps the exact divisor (2 ell). -/
theorem elementaryPolygonCount_le_rooted_row_potential (weight : State → ℝ) {rate : ℝ}
    (hRate : 0 ≤ rate) (hWeight : ∀ s, 1 ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s) (n : ℕ) :
    (elementaryPolygonCount n : ℝ) ≤
      2 * weight A.start * rate ^ (2 * n + 2) / (2 * (n : ℝ) + 4) := by
  have hCard : 2 * (2 * (n : ℝ) + 4) * (elementaryPolygonCount n : ℝ) ≤
      4 * (A.accepted A.start (2 * n + 2)).card := by
    exact_mod_cast A.directedPolygonCount_le_accepted_card n
  have hCount := A.accepted_card_le weight hRate hWeight hRow (2 * n + 2) A.start
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hCard, hCount]

end ContourMemoryAutomaton

end PEPSProofs.ReadoutBorn
