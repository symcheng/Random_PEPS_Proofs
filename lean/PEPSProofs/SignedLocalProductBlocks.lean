import PEPSProofs.SignedLocalProductGeometry

/-! The disjoint site supports of the rectangles in `app:separatortubes`
used in the proof of `thm:signedlocalproducts`. -/

namespace PEPSProofs.SignedLocalProduct

open TNLean.PEPS (TorusVertex)

variable {r L : ℕ}

/-- The `5 × n` site set in a complete square of side `2n`, with `n = 2r+6`. -/
def tubeBlock (a : TubeSquare r L) : Finset (TorusVertex L L) :=
  Finset.univ.image fun p : Fin (2 * r + 6) × Fin 5 ↦ tubeSite p.1 p.2 a

theorem tubeSite_mem_block (a : TubeSquare r L) {x y : ℕ} (hx : x < 2 * r + 6) (hy : y < 5) :
    tubeSite x y a ∈ tubeBlock a := by
  exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), Finset.mem_univ _, rfl⟩

theorem tubeLeft_mem_block (a : TubeSquare r L) : tubeLeft a ∈ tubeBlock a := by
  exact tubeSite_mem_block a (by omega) (by decide)

theorem tubeRight_mem_block (a : TubeSquare r L) : tubeRight a ∈ tubeBlock a := by
  exact tubeSite_mem_block a (by omega) (by decide)

/-- Taking the remainder recovers the offset within a complete interval. -/
theorem tube_axis_offset {m x : ℕ} (i : Fin (L / m)) (hx : x < m) :
    ((i.val * m + x : ℕ) : ZMod L).val % m = x := by
  have h := tube_origin_bound i
  rw [ZMod.val_natCast_of_lt (show i.val * m + x < L by omega)]
  exact Nat.mul_add_mod_of_lt hx

/-- A site in any candidate tube determines its coordinates within the tube. -/
theorem tubeSite_offsets {a b : TubeSquare r L} {p q : Fin (2 * r + 6) × Fin 5}
    (h : tubeSite p.1 p.2 a = tubeSite q.1 q.2 b) : p = q := by
  apply Prod.ext <;> apply Fin.ext
  · have hx := congrArg (fun v : TorusVertex L L ↦ v.1.val % (2 * (2 * r + 6))) h
    simpa only [tubeSite, tube_axis_offset a.1 (x := p.1.val) (by omega),
      tube_axis_offset b.1 (x := q.1.val) (by omega)] using hx
  · have hy := congrArg (fun v : TorusVertex L L ↦ v.2.val % (2 * (2 * r + 6))) h
    simpa only [tubeSite, tube_axis_offset a.2 (x := p.2.val) (by omega),
      tube_axis_offset b.2 (x := q.2.val) (by omega)] using hy

/-- Distinct candidate tubes use disjoint sets of site tensors. -/
theorem tubeBlock_disjoint {a b : TubeSquare r L} (h : a ≠ b) :
    Disjoint (tubeBlock a) (tubeBlock b) := by
  refine Finset.disjoint_left.mpr fun v ha hb ↦ ?_
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ha
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hb
  have he := hp.trans hq.symm
  have hpq : p = q := tubeSite_offsets he
  subst q
  exact h (tubeSite_injective p.1 p.2 he)

theorem tubeBlock_card (a : TubeSquare r L) : (tubeBlock a).card = 5 * (2 * r + 6) := by
  have hi : Function.Injective (fun p : Fin (2 * r + 6) × Fin 5 ↦ tubeSite p.1 p.2 a) :=
    fun _ _ h ↦ tubeSite_offsets h
  rw [tubeBlock, Finset.card_image_of_injective _ hi]
  simp [Nat.mul_comm]

end PEPSProofs.SignedLocalProduct
