import TNLean.PEPS.TorusLatticeGraph
import PEPSProofs.GaugeGroupingGaussianCoords

/-! A disjoint packing of rectangles in the cyclic square and its Gaussian entry labels. -/

open TNLean.PEPS QICLean.ComplexGaussian MeasureTheory
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

abbrev RectangleIndex (L h w : ℕ) := Fin (L / w) × Fin (L / h)
abbrev RectangleSite (h w : ℕ) := Fin w × Fin h
abbrev TorusEntry (p D : ℕ) := Fin p × (Fin D × Fin D × Fin D × Fin D)

private theorem packedCoordinate_lt {L k : ℕ} (i : Fin (L / k)) (j : Fin k) :
    k * i.val + j.val < L := by
  calc
    _ < k * i.val + k := Nat.add_lt_add_left j.isLt _
    _ = k * (i.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ k * (L / k) := Nat.mul_le_mul_left k (Nat.succ_le_of_lt i.isLt)
    _ ≤ L := by simpa [Nat.mul_comm] using Nat.div_mul_le_self L k

private theorem packedCoordinate_injective {L k : ℕ} [NeZero L]
    (i i' : Fin (L / k)) (j j' : Fin k)
    (h : (↑(k * i.val + j.val) : ZMod L) = ↑(k * i'.val + j'.val)) :
    i = i' ∧ j = j' := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (packedCoordinate_lt i j),
    ZMod.val_natCast_of_lt (packedCoordinate_lt i' j')] at hv
  have hk : 0 < k := (Nat.zero_le j.val).trans_lt j.isLt
  have hi := congrArg (fun v : ℕ ↦ v / k) hv
  have hj := congrArg (fun v : ℕ ↦ v % k) hv
  simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt,
    Nat.add_zero] at hi
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at hj
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- The `floor(L/h) floor(L/w)` rectangular site sets are disjoint. -/
def torusRectanglePacking (L h w : ℕ) [NeZero L] :
    RectangleIndex L h w × RectangleSite h w ↪ TorusVertex L L where
  toFun z := (↑(w * z.1.1.val + z.2.1.val), ↑(h * z.1.2.val + z.2.2.val))
  inj' := by
    intro ⟨⟨bx, by_⟩, ⟨x, y⟩⟩ ⟨⟨bx', by'⟩, ⟨x', y'⟩⟩ h
    obtain ⟨rfl, rfl⟩ := packedCoordinate_injective bx bx' x x' (congrArg Prod.fst h)
    obtain ⟨rfl, rfl⟩ := packedCoordinate_injective by_ by' y y' (congrArg Prod.snd h)
    rfl

/-- The site packing retains the physical and four virtual coordinates of every tensor entry. -/
def torusRectangleEntryPacking (L h w p D : ℕ) [NeZero L] :
    (RectangleIndex L h w × (RectangleSite h w × TorusEntry p D)) ↪
      (TorusVertex L L × TorusEntry p D) where
  toFun z := (torusRectanglePacking L h w (z.1, z.2.1), z.2.2)
  inj' := by
    intro a b he
    have hsite := (torusRectanglePacking L h w).injective (congrArg Prod.fst he)
    have hrect := congrArg (fun q : RectangleIndex L h w × RectangleSite h w ↦ q.1) hsite
    have hlocal := congrArg (fun q : RectangleIndex L h w × RectangleSite h w ↦ q.2) hsite
    have hentry := congrArg (fun q : TorusVertex L L × TorusEntry p D ↦ q.2) he
    exact Prod.ext hrect (Prod.ext hlocal hentry)

theorem card_rectangleEntries (p D h w : ℕ) :
    Fintype.card (RectangleSite h w × TorusEntry p D) = p * D ^ 4 * h * w := by
  simp only [RectangleSite, TorusEntry, Fintype.card_prod, Fintype.card_fin]
  ring

/-- All tensor entries of the packed rectangle lie within `u` of their reference entries. -/
def torusRectangleGoodEvent (L h w p D : ℕ) [NeZero L]
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ)
    (j : RectangleIndex L h w) : Set (Sample (TorusVertex L L × TorusEntry p D)) :=
  {z | ∀ i, ‖coordinate (torusRectangleEntryPacking L h w p D (j, i)) z - reference j i‖ ≤ u}

/-- Number of good rectangles in the disjoint square-torus packing. -/
noncomputable def torusGoodRectangleCount (L h w p D : ℕ) [NeZero L]
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ)
    (g : Sample (TorusVertex L L × TorusEntry p D)) : ℝ :=
  ∑ j, goodIndicator (torusRectangleGoodEvent L h w p D reference u j) g

/-- The torus packing has precisely the probability bound used in the manuscript, with
the actual number of physical and virtual coordinates per rectangle. -/
theorem torusGoodRectangleCount_lower_tail (L h w p D : ℕ) [NeZero L]
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ)
    (href : ∀ j i, ‖reference j i‖ ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    let π₀ := (u ^ 2 / 100) ^ (p * D ^ 4 * h * w)
    let m := (L / w) * (L / h)
    (law (TorusVertex L L × TorusEntry p D)).real
      {g | torusGoodRectangleCount L h w p D reference u g ≤ π₀ * m / 2} ≤
      Real.exp (-(π₀ * m) / 8) := by
  have he := packedGaussianRectangles_lower_tail (torusRectangleEntryPacking L h w p D)
    reference u href hu hu₁
  rw [card_rectangleEntries] at he
  simpa only [torusGoodRectangleCount, torusRectangleGoodEvent, RectangleIndex,
    Fintype.card_prod, Fintype.card_fin] using he

end PEPSProofs.GaugeGrouping
