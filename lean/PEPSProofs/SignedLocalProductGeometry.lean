import PEPSProofs.TorusPrefixGeometry

/-! The separated packing in `app:separatortubes` used by `thm:signedlocalproducts`.
The rank argument only needs separation between opposite ends, so the
horizontal coordinate suffices even for tubes in different rows. -/

namespace PEPSProofs.SignedLocalProduct

open TNLean.PEPS (TorusVertex torusGraph)

/-- Complete squares of side `2n`, where `n = 2r + 6`. -/
abbrev TubeSquare (r L : ℕ) :=
  Fin (L / (2 * (2 * r + 6))) × Fin (L / (2 * (2 * r + 6)))

/-- Numbering the candidate squares by the index used in the binomial bound. -/
def tubeSquareEquiv (r L : ℕ) :
    TubeSquare r L ≃ Fin ((L / (2 * (2 * r + 6))) ^ 2) := by
  rw [pow_two]
  exact finProdFinEquiv

variable {r L : ℕ}

/-- The far edge of every complete square lies within one period. -/
theorem tube_origin_bound {m : ℕ} (i : Fin (L / m)) :
    i.val * m + m ≤ L := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right m i.isLt).trans (Nat.div_mul_le_self L m)

/-- A fixed coordinate offset distinguishes all complete intervals. -/
theorem tube_axis_injective {m : ℕ} (hm : 0 < m) (d : ℕ) :
    Function.Injective (fun i : Fin (L / m) ↦ ((i.val * m + d : ℕ) : ZMod L)) := by
  intro i j h
  simp only [Nat.cast_add, add_left_inj] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (show i.val * m < L by have := tube_origin_bound i; omega),
      ZMod.val_natCast_of_lt (show j.val * m < L by have := tube_origin_bound j; omega)] at hv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm hv)

/-- Translate a zero-based coordinate from the chosen square to the torus. -/
def tubeSite (x y : ℕ) (i : TubeSquare r L) : TorusVertex L L :=
  ((i.1.val * (2 * (2 * r + 6)) + x : ℕ), (i.2.val * (2 * (2 * r + 6)) + y : ℕ))

theorem tubeSite_injective (x y : ℕ) : Function.Injective (tubeSite (r := r) (L := L) x y) := by
  intro i j h
  have hm : 0 < 2 * (2 * r + 6) := by omega
  exact Prod.ext (tube_axis_injective hm x (congrArg Prod.fst h))
    (tube_axis_injective hm y (congrArg Prod.snd h))

/-- Endpoint `a = (3,3)` in the one-based coordinates of the rectangle. -/
def tubeLeft (i : TubeSquare r L) : TorusVertex L L := tubeSite 2 2 i

/-- Endpoint `b = (n-2,3)` in the same coordinates, with `n = 2r + 6`. -/
def tubeRight (i : TubeSquare r L) : TorusVertex L L := tubeSite (2 * r + 6 - 3) 2 i

theorem tubeLeft_injective : Function.Injective (tubeLeft (r := r) (L := L)) :=
  tubeSite_injective 2 2

theorem tubeRight_injective : Function.Injective (tubeRight (r := r) (L := L)) :=
  tubeSite_injective (2 * r + 6 - 3) 2

/-- Every horizontal lift has magnitude at least `2r+1`. The margin inside
the last complete square also rules out short paths across the seam. -/
theorem tube_horizontal_displacement (i j : TubeSquare r L) {a : ℤ}
    (hx : (tubeRight j).1 = (tubeLeft i).1 + a) : 2 * r < a.natAbs := by
  by_contra! ha
  let m := 2 * (2 * r + 6)
  let x := i.1.val * m + 2
  let y := j.1.val * m + (2 * r + 6 - 3)
  have he : ((y : ℤ) : ZMod L) = (((x : ℤ) + a : ℤ) : ZMod L) := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast]
    exact hx
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hsmall : |(x : ℤ) + a - y| < (L : ℤ) := by
    have hi : i.1.val * m + m ≤ L := tube_origin_bound i.1
    have hj : j.1.val * m + m ≤ L := tube_origin_bound j.1
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd hsmall
  rcases le_or_gt i.1.val j.1.val with h | h
  · have := Nat.mul_le_mul_right m h
    omega
  · have hstep := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hstep
    omega

/-- The separation hypothesis for the rank bound holds for every pair
of candidate squares, hence also for any selection of good tubes. -/
theorem tube_endpoints_separated [NeZero L] [Fact (1 < L)] (i j : TubeSquare r L) :
    2 * (r : ℕ∞) < (torusGraph L L).edist (tubeLeft i) (tubeRight j) := by
  by_contra! hd
  have hv : tubeRight j ∈ torusPrefixBall (tubeLeft i) (2 * r) := by
    simpa [torusPrefixBall] using hd
  obtain ⟨a, b, hab, he⟩ := mem_torusPrefixBall_integer_displacement hv
  have ha : a.natAbs ≤ 2 * r := (Nat.le_add_right _ _).trans hab
  exact (tube_horizontal_displacement i j (a := a) (congrArg Prod.fst he)).not_ge ha

end PEPSProofs.SignedLocalProduct
