import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripGridMoves

/-! Identify the strip's integer edge labels with the real edges of
QICLean's finite square-lattice graph. -/

namespace PEPSProofs.ReadoutBorn.Strip

open ManyBody (squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)

/-- The vertex visited at this position in the row-major scan. -/
def vertexIndex {width height : ℕ} (v : DualCorner width height) : ℕ :=
  (width + 1) * v.2.val + v.1.val

theorem vertexIndex_column {width height : ℕ} (v : DualCorner width height) :
    vertexIndex v % (width + 1) = v.1.val := by
  unfold vertexIndex
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt v.1.isLt]

theorem vertexIndex_row {width height : ℕ} (v : DualCorner width height) :
    vertexIndex v / (width + 1) = v.2.val := by
  unfold vertexIndex
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt v.1.isLt, Nat.zero_add]

theorem vertexIndex_injective {width height : ℕ} :
    Function.Injective (vertexIndex (width := width) (height := height)) := by
  intro u v he
  have hX := congrArg (· % (width + 1)) he
  have hY := congrArg (· / (width + 1)) he
  simp only [vertexIndex_column] at hX
  simp only [vertexIndex_row] at hY
  exact Prod.ext (Fin.ext hX) (Fin.ext hY)

/-- An edge is addressed at its earlier vertex, with even labels for
east edges and odd labels for north edges. -/
def edgeAddress {width height : ℕ} : Sym2 (DualCorner width height) → ℕ :=
  Sym2.lift ⟨fun u v => 2 * min (vertexIndex u) (vertexIndex v) + (if u.1 = v.1 then 1 else 0), by
    intro u v
    dsimp only
    rw [min_comm]
    by_cases he : u.1 = v.1
    · rw [ite_eq_left he, ite_eq_left he.symm]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]⟩

/-- Decode the earlier vertex of an addressed edge. -/
def edgeSource (label : ℕ) : ℕ := label / 2

/-- Decode the later vertex of an addressed edge. -/
def edgeTarget (width label : ℕ) : ℕ :=
  edgeSource label + if label % 2 = 0 then 1 else width + 1

private theorem decode_horizontal (width a : ℕ) :
    edgeSource (2 * a) = a ∧ edgeTarget width (2 * a) = a + 1 := by
  have hMod : (2 * a) % 2 = 0 := by omega
  simp only [edgeTarget, edgeSource, hMod, ite_true]
  omega

private theorem decode_vertical (width a : ℕ) :
    edgeSource (2 * a + 1) = a ∧ edgeTarget width (2 * a + 1) = a + (width + 1) := by
  have hMod : (2 * a + 1) % 2 = 1 := by omega
  simp only [edgeTarget, edgeSource, hMod, Nat.one_ne_zero, ite_false]
  omega

/-- For a true grid edge the decoded scan addresses are its two actual
vertices, in scan order. -/
theorem edgeAddress_endpoints {width height : ℕ} {u v : DualCorner width height}
    (h : (squareLatticeGraph (width + 1) (height + 1)).Adj u v) :
    edgeSource (edgeAddress s(u, v)) = min (vertexIndex u) (vertexIndex v) ∧
      edgeTarget width (edgeAddress s(u, v)) = max (vertexIndex u) (vertexIndex v) := by
  rw [squareLatticeGraph_adj] at h
  unfold edgeAddress
  rw [Sym2.lift_mk]
  simp only
  rcases h with h | h
  · obtain ⟨hy, hx⟩ := h
    have hNe : u.1 ≠ v.1 := by
      intro he
      rw [he] at hx
      omega
    simp only [hNe, ite_false, Nat.add_zero]
    obtain ⟨hSource, hTarget⟩ := decode_horizontal width (min (vertexIndex u) (vertexIndex v))
    refine ⟨hSource, hTarget.trans ?_⟩
    simp only [vertexIndex, hy]
    omega
  · obtain ⟨hx, hy⟩ := h
    simp only [hx, ite_true]
    obtain ⟨hSource, hTarget⟩ := decode_vertical width (min (vertexIndex u) (vertexIndex v))
    refine ⟨hSource, hTarget.trans ?_⟩
    rcases hy with hu | hv
    · have hV : vertexIndex v = vertexIndex u + (width + 1) := by
        simp only [vertexIndex, hx, ← hu, Nat.mul_add, Nat.mul_one]
        omega
      omega
    · have hU : vertexIndex u = vertexIndex v + (width + 1) := by
        simp only [vertexIndex, ← hx, ← hv, Nat.mul_add, Nat.mul_one]
        omega
      omega

/-- Distinct real grid edges have distinct integer port labels. -/
theorem edgeAddress_inj_on_grid {width height : ℕ} {u v x y : DualCorner width height}
    (huv : (squareLatticeGraph (width + 1) (height + 1)).Adj u v)
    (hxy : (squareLatticeGraph (width + 1) (height + 1)).Adj x y)
    (he : edgeAddress s(u, v) = edgeAddress s(x, y)) : s(u, v) = s(x, y) := by
  obtain ⟨hLo₁, hHi₁⟩ := edgeAddress_endpoints huv
  obtain ⟨hLo₂, hHi₂⟩ := edgeAddress_endpoints hxy
  have hLo := hLo₁.symm.trans ((congrArg edgeSource he).trans hLo₂)
  have hHi := hHi₁.symm.trans ((congrArg (edgeTarget width) he).trans hHi₂)
  suffices hPair : (vertexIndex u = vertexIndex x ∧ vertexIndex v = vertexIndex y) ∨
      (vertexIndex u = vertexIndex y ∧ vertexIndex v = vertexIndex x) by
    exact Sym2.eq_iff.mpr (hPair.imp (fun h => ⟨vertexIndex_injective h.1, vertexIndex_injective h.2⟩)
      (fun h => ⟨vertexIndex_injective h.1, vertexIndex_injective h.2⟩))
  omega

private theorem mem_outgoing_east {width height : ℕ} (v : DualCorner width height)
    (hv : v.1.val < width) : 2 * vertexIndex v ∈ outgoingPorts width height (vertexIndex v) := by
  unfold outgoingPorts
  rw [vertexIndex_column, ite_eq_left hv]
  exact List.mem_append_left _ List.mem_cons_self

private theorem mem_outgoing_north {width height : ℕ} (v : DualCorner width height)
    (hv : v.2.val < height) : 2 * vertexIndex v + 1 ∈ outgoingPorts width height (vertexIndex v) := by
  unfold outgoingPorts
  rw [vertexIndex_row, ite_eq_left hv]
  exact List.mem_append_right _ List.mem_cons_self

/-- At its earlier vertex every true grid edge is among the available
outgoing choices of the strip transfer. -/
theorem edgeAddress_mem_outgoing {width height : ℕ} {u v : DualCorner width height}
    (h : (squareLatticeGraph (width + 1) (height + 1)).Adj u v) :
    edgeAddress s(u, v) ∈ outgoingPorts width height (edgeSource (edgeAddress s(u, v))) := by
  have hSource := (edgeAddress_endpoints h).1
  rw [hSource]
  rw [squareLatticeGraph_adj] at h
  unfold edgeAddress
  rw [Sym2.lift_mk]
  simp only
  rcases h with h | h
  · obtain ⟨hy, hx⟩ := h
    have hNe : u.1 ≠ v.1 := by
      intro he
      rw [he] at hx
      omega
    simp only [hNe, ite_false, Nat.add_zero]
    rcases hx with hX | hX
    · have hV : vertexIndex v = vertexIndex u + 1 := by
        simp only [vertexIndex, hy, ← hX, Nat.add_assoc]
      rw [min_eq_left (by omega)]
      exact mem_outgoing_east u (by have := v.1.isLt; omega)
    · have hU : vertexIndex u = vertexIndex v + 1 := by
        simp only [vertexIndex, ← hy, ← hX, Nat.add_assoc]
      rw [min_eq_right (by omega)]
      exact mem_outgoing_east v (by have := u.1.isLt; omega)
  · obtain ⟨hx, hy⟩ := h
    simp only [hx, ite_true]
    rcases hy with hY | hY
    · have hV : vertexIndex v = vertexIndex u + (width + 1) := by
        simp only [vertexIndex, hx, ← hY, Nat.mul_add, Nat.mul_one]
        omega
      rw [min_eq_left (by omega)]
      exact mem_outgoing_north u (by have := v.2.isLt; omega)
    · have hU : vertexIndex u = vertexIndex v + (width + 1) := by
        simp only [vertexIndex, ← hx, ← hY, Nat.mul_add, Nat.mul_one]
        omega
      rw [min_eq_right (by omega)]
      exact mem_outgoing_north v (by have := u.2.isLt; omega)

end PEPSProofs.ReadoutBorn.Strip
