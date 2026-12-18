import PEPSProofs.ReadoutContourCountBoxCode
import PEPSProofs.ReadoutContourCountWideDilation

/-! Each dual edge of a padded support crosses exactly one primal
outward edge. The two perimeter conventions give the same count. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor squareLatticeGraph_adj_right
  squareLatticeGraph_adj_up)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

theorem squareAdj_cases {P : SquareLatticeVertex w h → SquareLatticeVertex w h → Prop}
    (hSymm : ∀ ⦃a b⦄, P a b → P b a)
    (hRight : ∀ (x : Fin w) (y : Fin h) (hx : x.val + 1 < w), P (x, y) (⟨x.val + 1, hx⟩, y))
    (hUp : ∀ (x : Fin w) (y : Fin h) (hy : y.val + 1 < h), P (x, y) (x, ⟨y.val + 1, hy⟩))
    {a b : SquareLatticeVertex w h} (e : (squareLatticeGraph w h).Adj a b) : P a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  rw [squareLatticeGraph_adj] at e
  rcases e with ⟨rfl, hx | hx⟩ | ⟨rfl, hy | hy⟩
  · have hB : bx = ⟨ax.val + 1, hx ▸ bx.isLt⟩ := Fin.ext hx.symm
    simpa only [← hB] using hRight ax ay (hx ▸ bx.isLt)
  · have hA : ax = ⟨bx.val + 1, hx ▸ ax.isLt⟩ := Fin.ext hx.symm
    exact hSymm (by simpa only [← hA] using hRight bx ay (hx ▸ ax.isLt))
  · have hB : by' = ⟨ay.val + 1, hy ▸ by'.isLt⟩ := Fin.ext hy.symm
    simpa only [← hB] using hUp ax ay (hy ▸ by'.isLt)
  · have hA : ay = ⟨by'.val + 1, hy ▸ ay.isLt⟩ := Fin.ext hy.symm
    exact hSymm (by simpa only [← hA] using hUp ax by' (hy ▸ ay.isLt))

/-- An undirected grid edge is addressed by orientation and lower endpoint. -/
private def gridEdgeAddress : Sym2 (SquareLatticeVertex w h) → Bool × (ℕ × ℕ) :=
  Sym2.lift ⟨fun a b ↦ (decide (a.1 = b.1), min a.1.val b.1.val, min a.2.val b.2.val),
    fun a b ↦ by simp [min_comm, eq_comm]⟩

private theorem gridEdgeAddress_right (x : Fin w) (y : Fin h) (hx : x.val + 1 < w) :
    gridEdgeAddress s((x, y), ((⟨x.val + 1, hx⟩ : Fin w), y)) = (false, x.val, y.val) := by
  have hNe : x ≠ ⟨x.val + 1, hx⟩ := fun he ↦ by
    have he' : x.val = x.val + 1 := congrArg Fin.val he
    omega
  simp [gridEdgeAddress, hNe]

private theorem gridEdgeAddress_up (x : Fin w) (y : Fin h) (hy : y.val + 1 < h) :
    gridEdgeAddress s((x, y), (x, (⟨y.val + 1, hy⟩ : Fin h))) = (true, x.val, y.val) := by
  simp [gridEdgeAddress]

private def addressEndpoints (d : Bool × (ℕ × ℕ)) : Sym2 (ℕ × ℕ) :=
  if d.1 then s(d.2, (d.2.1, d.2.2 + 1)) else s(d.2, (d.2.1 + 1, d.2.2))

private theorem gridEdgeAddress_endpoints {a b : SquareLatticeVertex w h} (e : (squareLatticeGraph w h).Adj a b) :
    addressEndpoints (gridEdgeAddress s(a, b)) = Sym2.map (fun v ↦ (v.1.val, v.2.val)) s(a, b) := by
  refine squareAdj_cases (P := fun a b ↦ addressEndpoints (gridEdgeAddress s(a, b)) =
    Sym2.map (fun v ↦ (v.1.val, v.2.val)) s(a, b)) ?_ ?_ ?_ e
  · intro a b he
    rw [Sym2.eq_swap (a := b) (b := a)]
    exact he
  · intro x y hx
    rw [gridEdgeAddress_right]
    rfl
  · intro x y hy
    rw [gridEdgeAddress_up]
    rfl

private theorem gridEdgeAddress_inj {a b c d : SquareLatticeVertex w h} (e : (squareLatticeGraph w h).Adj a b)
    (e' : (squareLatticeGraph w h).Adj c d) (he : gridEdgeAddress s(a, b) = gridEdgeAddress s(c, d)) :
    s(a, b) = s(c, d) := by
  have hCoord : Function.Injective (fun v : SquareLatticeVertex w h ↦ (v.1.val, v.2.val)) := fun _ _ hEq ↦
    Prod.ext (Fin.ext (congrArg Prod.fst hEq)) (Fin.ext (congrArg Prod.snd hEq))
  apply Sym2.map.injective hCoord
  rw [← gridEdgeAddress_endpoints e, ← gridEdgeAddress_endpoints e', he]

private def crossedAddress (d : Bool × (ℕ × ℕ)) : Bool × (ℕ × ℕ) :=
  if d.1 then (false, d.2.1, d.2.2 + 1) else (true, d.2.1 + 1, d.2.2)

private theorem crossedAddress_inj : Function.Injective crossedAddress := by
  intro ⟨p, x, y⟩ ⟨q, u, v⟩ hEq
  cases p <;> cases q <;> simp_all [crossedAddress]

def primalDualEdge (a b : SquareLatticeVertex w h) : Sym2 (DualCorner w h) :=
  let x := min a.1.val b.1.val
  let y := min a.2.val b.2.val
  if a.1 = b.1 then
    let s := max a.2.val b.2.val
    s(dualCornerAt x s (by have := a.1.isLt; omega) (by have := a.2.isLt; have := b.2.isLt; omega),
      dualCornerAt (x + 1) s (by have := a.1.isLt; omega) (by have := a.2.isLt; have := b.2.isLt; omega))
  else
    let s := max a.1.val b.1.val
    s(dualCornerAt s y (by have := a.1.isLt; have := b.1.isLt; omega) (by have := a.2.isLt; omega),
      dualCornerAt s (y + 1) (by have := a.1.isLt; have := b.1.isLt; omega) (by have := a.2.isLt; omega))

theorem primalDualEdge_swap (a b : SquareLatticeVertex w h) : primalDualEdge a b = primalDualEdge b a := by
  unfold primalDualEdge
  simp only [min_comm, max_comm, eq_comm]

theorem primalDualEdge_right (x : Fin w) (y : Fin h) (hx : x.val + 1 < w) :
    primalDualEdge (x, y) (⟨x.val + 1, hx⟩, y) =
      s(dualCornerAt (x.val + 1) y.val (by omega) y.isLt.le,
        dualCornerAt (x.val + 1) (y.val + 1) (by omega) (Nat.succ_le_of_lt y.isLt)) := by
  have hNe : x ≠ ⟨x.val + 1, hx⟩ := fun he ↦ by
    have he' : x.val = x.val + 1 := congrArg Fin.val he
    omega
  simp [primalDualEdge, hNe, dualCornerAt]

theorem primalDualEdge_up (x : Fin w) (y : Fin h) (hy : y.val + 1 < h) :
    primalDualEdge (x, y) (x, ⟨y.val + 1, hy⟩) =
      s(dualCornerAt x.val (y.val + 1) x.isLt.le (by omega),
        dualCornerAt (x.val + 1) (y.val + 1) (Nat.succ_le_of_lt x.isLt) (by omega)) := by
  simp [primalDualEdge, dualCornerAt]

private theorem gridEdgeAddress_primalDualEdge {a b : SquareLatticeVertex w h}
    (e : (squareLatticeGraph w h).Adj a b) :
    gridEdgeAddress (primalDualEdge a b) = crossedAddress (gridEdgeAddress s(a, b)) := by
  refine squareAdj_cases (P := fun a b ↦ gridEdgeAddress (primalDualEdge a b) =
    crossedAddress (gridEdgeAddress s(a, b))) ?_ ?_ ?_ e
  · intro a b he
    rw [primalDualEdge_swap b a, Sym2.eq_swap (a := b) (b := a)]
    exact he
  · intro x y hx
    rw [primalDualEdge_right, gridEdgeAddress_right]
    simp [gridEdgeAddress, crossedAddress, dualCornerAt]
  · intro x y hy
    rw [primalDualEdge_up, gridEdgeAddress_up]
    have hNe : (⟨x.val, Nat.lt_succ_of_le x.isLt.le⟩ : Fin (w + 1)) ≠
        ⟨x.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt x.isLt)⟩ :=
      fun he ↦ by
        have he' : x.val = x.val + 1 := congrArg Fin.val he
        omega
    simp [gridEdgeAddress, crossedAddress, dualCornerAt, hNe]

theorem primalDualEdge_mem_iff (S : Finset (SquareLatticeVertex w h))
    {a b : SquareLatticeVertex w h} (e : (squareLatticeGraph w h).Adj a b) :
    primalDualEdge a b ∈ (contourDualGraph w h (boxCellContour S)).edgeFinset ↔ (a ∈ S ↔ b ∉ S) := by
  refine squareAdj_cases (P := fun a b ↦ primalDualEdge a b ∈ (contourDualGraph w h (boxCellContour S)).edgeFinset ↔
    (a ∈ S ↔ b ∉ S)) ?_ ?_ ?_ e
  · intro a b he
    rw [primalDualEdge_swap b a, he]
    tauto
  · intro x y hx
    have he := squareLatticeGraph_adj_right x y hx
    rw [← boxCellContour_crosses_iff S he, primalDualEdge_right, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      crosses_right_iff _ hx y.isLt, ← dualVertical_boxCellContour,
      dualVertical_ne_zero_iff _ hx.le y.isLt]
  · intro x y hy
    have he := squareLatticeGraph_adj_up x y hy
    rw [← boxCellContour_crosses_iff S he, primalDualEdge_up, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      crosses_up_iff _ x.isLt hy, ← dualHorizontal_boxCellContour,
      dualHorizontal_ne_zero_iff _ x.isLt hy.le]

theorem exists_primalDualEdge (S : Finset (SquareLatticeVertex w h)) (hPad : HasCellPadding S)
    {u v : DualCorner w h} (he : (contourDualGraph w h (boxCellContour S)).Adj u v) :
    ∃ a b, (squareLatticeGraph w h).Adj a b ∧ primalDualEdge a b = s(u, v) := by
  refine squareAdj_cases (P := fun u v ↦ (contourDualGraph w h (boxCellContour S)).Adj u v →
    ∃ a b, (squareLatticeGraph w h).Adj a b ∧ primalDualEdge a b = s(u, v)) ?_ ?_ ?_
      (contourDualGraph_le _ he) he
  · intro a b h hBA
    rw [Sym2.eq_swap (a := b) (b := a)]
    exact h hBA.symm
  · intro x y hx hadj
    have hx' : x.val < w := by omega
    have hy' : y.val ≤ h := Nat.le_of_lt_succ y.isLt
    have hbit : (boxCellContour S).horizontal x.val y.val ≠ 0 := by
      rw [← dualHorizontal_boxCellContour, dualHorizontal_ne_zero_iff _ hx' hy']
      exact hadj
    obtain ⟨_, hy₀, hy₁⟩ := boxCellContour_horizontal_interior S hPad hbit
    let xx : Fin w := ⟨x.val, hx'⟩
    let yy : Fin h := ⟨y.val - 1, by omega⟩
    have hStep : yy.val + 1 = y.val := by dsimp only [yy]; omega
    have hY : yy.val + 1 < h := hStep ▸ hy₁
    refine ⟨(xx, yy), (xx, ⟨yy.val + 1, hY⟩), squareLatticeGraph_adj_up xx yy hY, ?_⟩
    rw [primalDualEdge_up]
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨Prod.ext rfl (Fin.ext hStep), Prod.ext rfl (Fin.ext hStep)⟩
  · intro x y hy hadj
    have hx' : x.val ≤ w := Nat.le_of_lt_succ x.isLt
    have hy' : y.val < h := by omega
    have hbit : (boxCellContour S).vertical x.val y.val ≠ 0 := by
      rw [← dualVertical_boxCellContour, dualVertical_ne_zero_iff _ hx' hy']
      exact hadj
    obtain ⟨hx₀, hx₁, _⟩ := boxCellContour_vertical_interior S hPad hbit
    let xx : Fin w := ⟨x.val - 1, by omega⟩
    let yy : Fin h := ⟨y.val, hy'⟩
    have hStep : xx.val + 1 = x.val := by dsimp only [xx]; omega
    have hX : xx.val + 1 < w := hStep ▸ hx₁
    refine ⟨(xx, yy), (⟨xx.val + 1, hX⟩, yy), squareLatticeGraph_adj_right xx yy hX, ?_⟩
    rw [primalDualEdge_right]
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨Prod.ext (Fin.ext hStep) rfl, Prod.ext (Fin.ext hStep) rfl⟩

def outwardCellPairs (S : Finset (SquareLatticeVertex w h)) :
    Finset (SquareLatticeVertex w h × SquareLatticeVertex w h) :=
  (S ×ˢ (Finset.univ \ S)).filter fun p ↦ (squareLatticeGraph w h).Adj p.1 p.2

theorem mem_outwardCellPairs {S : Finset (SquareLatticeVertex w h)} {a b : SquareLatticeVertex w h} :
    (a, b) ∈ outwardCellPairs S ↔ a ∈ S ∧ b ∉ S ∧ (squareLatticeGraph w h).Adj a b := by
  simp [outwardCellPairs, and_assoc]

theorem card_outwardCellPairs (S : Finset (SquareLatticeVertex w h)) :
    (outwardCellPairs S).card = supportBoundaryCount (squareLatticeGraph w h) S := by
  classical
  rw [Finset.card_eq_sum_ones, outwardCellPairs, Finset.sum_filter, Finset.sum_product]
  unfold supportBoundaryCount
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_boole]
  apply congrArg Finset.card
  ext b
  simp [and_comm]

/-- The perimeter counted by contour words equals the number of
outward primal edges of the same padded support. -/
theorem boxPerimeter_eq_supportBoundaryCount (S : Finset (SquareLatticeVertex w h))
    (hPad : HasCellPadding S) : boxPerimeter S = supportBoundaryCount (squareLatticeGraph w h) S := by
  rw [← card_outwardCellPairs, boxPerimeter]
  symm
  refine Finset.card_bij (fun p _ ↦ primalDualEdge p.1 p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, e⟩ := mem_outwardCellPairs.mp hab
    exact (primalDualEdge_mem_iff S e).mpr (iff_of_true ha hb)
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hEq
    obtain ⟨ha, hb, e⟩ := mem_outwardCellPairs.mp hab
    obtain ⟨hc, _, e'⟩ := mem_outwardCellPairs.mp hcd
    have he := congrArg gridEdgeAddress hEq
    rw [gridEdgeAddress_primalDualEdge e, gridEdgeAddress_primalDualEdge e'] at he
    rcases Sym2.eq_iff.mp (gridEdgeAddress_inj e e' (crossedAddress_inj he)) with h | h
    · exact Prod.ext h.1 h.2
    · exact (hb (h.2.symm ▸ hc)).elim
  · intro edge hedge
    obtain ⟨u, v⟩ := edge
    have he : (contourDualGraph w h (boxCellContour S)).Adj u v :=
      SimpleGraph.mem_edgeFinset.mp hedge
    obtain ⟨a, b, hab, hEq⟩ := exists_primalDualEdge S hPad he
    have hMem : a ∈ S ↔ b ∉ S := (primalDualEdge_mem_iff S hab).mp (hEq.symm ▸ hedge)
    by_cases ha : a ∈ S
    · exact ⟨(a, b), mem_outwardCellPairs.mpr ⟨ha, hMem.mp ha, hab⟩, hEq⟩
    · have hb : b ∈ S := by by_contra hn; exact ha (hMem.mpr hn)
      exact ⟨(b, a), mem_outwardCellPairs.mpr ⟨hb, ha, hab.symm⟩, (primalDualEdge_swap b a).trans hEq⟩

end PEPSProofs.ReadoutBorn
