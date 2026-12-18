import PEPSProofs.ReadoutContourCountCycleOrientation
import PEPSProofs.ReadoutContourCountPolygons

/-! Encode the normalized simple grid cycle as the relative-turn word used
by the elementary contour series. -/

open ManyBody (squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ} {G : SimpleGraph (DualCorner w h)}

def gridPoint (a : DualCorner w h) : ℤ × ℤ := (a.1.val, a.2.val)

theorem gridPoint_injective : Function.Injective (gridPoint (w := w) (h := h)) := by
  intro a b he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (a.1.val : ℤ) = (b.1.val : ℤ) at hx
  change (a.2.val : ℤ) = (b.2.val : ℤ) at hy
  exact Prod.ext (Fin.ext (by exact_mod_cast hx)) (Fin.ext (by exact_mod_cast hy))

private def stepDirection (a b : DualCorner w h) : Fin 4 :=
  if a.2 = b.2 then
    if a.1.val + 1 = b.1.val then 0 else 2
  else if a.2.val + 1 = b.2.val then 1 else 3

private theorem stepDirection_coord {a b : DualCorner w h}
    (e : (squareLatticeGraph (w + 1) (h + 1)).Adj a b) : step (stepDirection a b) = gridPoint b - gridPoint a := by
  rw [squareLatticeGraph_adj] at e
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [squareLatticeHorizontalNeighbor, squareLatticeVerticalNeighbor] at e
  rcases e with ⟨rfl, hx | hx⟩ | ⟨rfl, hy | hy⟩
  · simp [stepDirection, step, gridPoint, hx, Prod.sub_def]
    omega
  · have hn : ¬ ax.val + 1 = bx.val := by omega
    norm_num [stepDirection, step, gridPoint, Prod.sub_def, hn]
    omega
  · have hn : ay ≠ by' := by
      rintro rfl
      omega
    norm_num [stepDirection, step, gridPoint, Prod.sub_def, hn, hy]
    omega
  · have hn : ay ≠ by' := by
      rintro rfl
      omega
    have hn' : ¬ ay.val + 1 = by'.val := by omega
    norm_num [stepDirection, step, gridPoint, Prod.sub_def, hn, hn']
    omega

private def walkDirections {a b : DualCorner w h} : G.Walk a b → List (Fin 4)
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ a c _ _ p => stepDirection a c :: walkDirections p

private theorem walkDirections_length {a b : DualCorner w h} (p : G.Walk a b) :
    (walkDirections p).length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [walkDirections, ih]

private theorem walkDirections_concat {a b c : DualCorner w h} (p : G.Walk a b) (e : G.Adj b c) :
    walkDirections (p.concat e) = walkDirections p ++ [stepDirection b c] := by
  induction p with
  | nil => rfl
  | cons e' p ih => simp [walkDirections, SimpleGraph.Walk.concat_cons, ih]

private theorem scan_walkDirections (hG : G ≤ squareLatticeGraph (w + 1) (h + 1))
    {a b : DualCorner w h} (p : G.Walk a b) (origin : ℤ × ℤ) :
    (walkDirections p).scanl (fun v d ↦ (v.1 + (step d).1, v.2 + (step d).2)) (gridPoint a - origin) =
      p.support.map (fun v ↦ gridPoint v - origin) := by
  induction p with
  | nil => rfl
  | @cons a c b e p ih =>
    simp only [walkDirections, List.scanl_cons, Walk.support_cons, List.map_cons, List.cons.injEq, true_and]
    have hStep : ((gridPoint a - origin).1 + (step (stepDirection a c)).1,
        (gridPoint a - origin).2 + (step (stepDirection a c)).2) = gridPoint c - origin := by
      rw [stepDirection_coord (hG e)]
      change (gridPoint a - origin) + (gridPoint c - gridPoint a) = gridPoint c - origin
      abel
    rw [hStep, ih]

private theorem opposite_step (d : Fin 4) : step (d + 2) = -step d := by
  have h : ∀ d : Fin 4, step (d + 2) = -step d := by decide +kernel
  exact h d

private theorem no_backtrack (hG : G ≤ squareLatticeGraph (w + 1) (h + 1))
    {a b : DualCorner w h} (p : G.Walk a b) (hp : p.IsTrail) :
    (walkDirections p).IsChain (fun x y ↦ y ≠ x + 2) := by
  induction p with
  | nil => simp [walkDirections]
  | @cons a c b e p ih =>
    have hp' : p.IsTrail ∧ s(a, c) ∉ p.edges := by rwa [Walk.isTrail_cons] at hp
    have hTail := ih hp'.1
    cases p with
    | nil => simp [walkDirections]
    | @cons c d b e' q =>
      change (stepDirection a c :: stepDirection c d :: walkDirections q).IsChain _
      refine List.isChain_cons_cons.mpr ⟨?_, hTail⟩
      intro hOpp
      have he : step (stepDirection a c) = gridPoint c - gridPoint a := stepDirection_coord (hG e)
      have he' : step (stepDirection c d) = gridPoint d - gridPoint c := stepDirection_coord (hG e')
      have hSum : gridPoint d - gridPoint a = 0 := calc
        _ = (gridPoint d - gridPoint c) + (gridPoint c - gridPoint a) := by abel
        _ = _ := by rw [← he', ← he, hOpp, opposite_step, neg_add_cancel]
      have hEq := gridPoint_injective (sub_eq_zero.mp hSum)
      apply hp'.2
      rw [Walk.edges_cons]
      exact List.mem_cons.mpr (Or.inl (by rw [← hEq, Sym2.eq_swap]))

private theorem turn_surjective_next (a b : Fin 4) (hne : b ≠ a + 2) : ∃ d : Fin 3, turn a d = b := by
  have ht : ∀ a b : Fin 4, b ≠ a + 2 → ∃ d : Fin 3, turn a d = b := by decide +kernel
  exact ht a b hne

private theorem encode_turns {a : Fin 4} (ds : List (Fin 4))
    (h : (a :: ds).IsChain (fun x y ↦ y ≠ x + 2)) :
    ∃ ts : List (Fin 3), ts.length = ds.length ∧ ts.scanl turn a = a :: ds := by
  induction ds generalizing a with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b ds ih =>
    obtain ⟨hne, hTail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨d, hd⟩ := turn_surjective_next a b hne
    obtain ⟨ts, hLen, hTs⟩ := ih hTail
    refine ⟨d :: ts, by simp [hLen], ?_⟩
    simp [List.scanl_cons, hd, hTs]


private theorem stepDirection_of_east {a b : DualCorner w h} (he : IsGridEast a b) :
    stepDirection a b = 0 := by
  simp [stepDirection, he.1, he.2]

private theorem stepDirection_of_south {a b : DualCorner w h} (hn : IsGridNorth a b) :
    stepDirection b a = 3 := by
  have hy : b.2 ≠ a.2 := by
    intro h
    have e := congrArg Fin.val h
    have hStep := hn.1
    omega
  have hy₁ : ¬ b.2.val + 1 = a.2.val := by have e := hn.1; omega
  simp [stepDirection, hy, hy₁]

/-- The canonical traversal of a simple grid cycle is one of the
relative-turn words counted by the elementary polygon series.
Its vertices are exactly the cycle vertices translated to the origin. -/
theorem canonical_grid_cycle_polygon_word (hG : G ≤ squareLatticeGraph (w + 1) (h + 1))
    {a : DualCorner w h} {p : G.Walk a a} (hc : p.IsCycle)
    (hFirst : ∀ v ∈ p.support, toLex a ≤ toLex v)
    (hEast : IsGridEast a p.snd) (hNorth : IsGridNorth a p.penultimate) :
    ∃ n, ∃ word : Fin (2 * n + 2) → Fin 3, p.length = 2 * n + 4 ∧ isPolygon word ∧
      polygonVertices word = p.support.tail.map (fun v ↦ gridPoint v - gridPoint a) := by
  obtain ⟨n, hLen⟩ := grid_cycle_length hG hc
  have hStart : ∃ ds : List (Fin 4), walkDirections p = 0 :: ds := by
    cases p with
    | nil => exact (hc.not_nil Walk.Nil.nil).elim
    | cons e p =>
      simp only [Walk.snd_cons] at hEast
      exact ⟨walkDirections p, by rw [walkDirections, stepDirection_of_east hEast]⟩
  obtain ⟨ds, hds⟩ := hStart
  have hEndDir : (walkDirections p).getLast? = some 3 := by
    have hA := p.adj_penultimate hc.not_nil
    have hD : walkDirections p = walkDirections p.dropLast ++ [3] := calc
      _ = walkDirections (p.dropLast.concat hA) := congrArg walkDirections (Walk.concat_dropLast hA).symm
      _ = _ := by rw [walkDirections_concat, stepDirection_of_south hNorth]
    rw [hD]
    simp
  have hdsNonempty : ds ≠ [] := by
    rintro rfl
    have h' := walkDirections_length p
    rw [hds, hLen] at h'
    simp at h'
  have hdsLast : ds.getLast? = some 3 := by
    cases ds with
    | nil => exact (hdsNonempty rfl).elim
    | cons d t => simpa [hds] using hEndDir
  let mid := ds.dropLast
  have hWhole : (0 :: mid) ++ [3] = walkDirections p := by
    rw [hds, List.cons_append]
    exact congrArg (List.cons 0) (List.dropLast_append_getLast? 3 (by simp [hdsLast]))
  have hChain := (no_backtrack hG p hc.isTrail).prefix (show 0 :: mid <+: walkDirections p from ⟨[3], hWhole⟩)
  obtain ⟨ts, hts, hScan⟩ := encode_turns mid hChain
  have htsLen : ts.length = 2 * n + 2 := by
    have h := congrArg List.length hWhole
    simp only [List.length_append, List.length_cons, List.length_nil, walkDirections_length, hLen] at h
    omega
  let word : Fin (2 * n + 2) → Fin 3 := fun i ↦ ts.get (i.cast htsLen.symm)
  have hWord : List.ofFn word = ts := by
    apply List.ext_getElem
    · simp [htsLen]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, word]
      rfl
  have hDirs : polygonDirections word = walkDirections p := by
    rw [polygonDirections, hWord, hScan, hWhole]
  have hVerts : polygonVertices word = p.support.tail.map (fun v ↦ gridPoint v - gridPoint a) := by
    rw [polygonVertices, hDirs]
    have hs := congrArg List.tail (scan_walkDirections hG p (gridPoint a))
    simpa only [sub_self, show (0 : ℤ × ℤ) = (0, 0) from rfl, List.map_tail] using hs
  refine ⟨n, word, hLen, ?_, hVerts⟩
  unfold isPolygon
  rw [hVerts]
  refine ⟨?_, ?_, ?_⟩
  · have hLast : p.support.tail.getLast? = some a := by
      cases p with
      | nil => exact (hc.not_nil Walk.Nil.nil).elim
      | cons e q =>
        simp only [Walk.support_cons, List.tail_cons]
        have hn : q.support ≠ [] := by simp
        rw [List.getLast?_eq_some_getLast hn, q.getLast_support]
    rw [List.getLast?_map, hLast]
    simp only [Option.map_some, sub_self]
    rfl
  · exact hc.support_nodup.map (fun u v he ↦ gridPoint_injective (sub_left_injective he))
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hpU := List.mem_of_mem_tail hu
    rcases Prod.Lex.toLex_le_toLex.mp (hFirst u hpU) with hx | ⟨hx, hy⟩
    · left
      change a.1.val < u.1.val at hx
      change 0 < (u.1.val : ℤ) - (a.1.val : ℤ)
      omega
    · right
      have hx' := congrArg Fin.val hx
      change a.2.val ≤ u.2.val at hy
      change (u.1.val : ℤ) - (a.1.val : ℤ) = 0 ∧ 0 ≤ (u.2.val : ℤ) - (a.2.val : ℤ)
      omega

end PEPSProofs.ReadoutBorn
