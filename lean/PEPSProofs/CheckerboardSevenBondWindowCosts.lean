import PEPSProofs.CheckerboardSevenBondTiles

/-! Site, boundary, turn and isolated-hole statistics in the D=7 local inequality. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow
local notation "atSite" => readoutEightTorusWindowVertex
local notation "word" => readoutEightTorusWord
local notation "halo" => checkerboardSevenFaceHalo (L := L)
open CheckerboardNine (oriented cornerOffset)

def occupied (w : W) : ℝ := (readoutEightWindowOccupied w : ℝ)

def boundary (w : W) : ℝ := (readoutEightWindowBoundary w : ℝ)

def turnsAt (w : W) : ℝ :=
  (∑ i : Fin 8, (readoutEightWindowTurn (w ∘ readoutEightWindowSymmetry i) : ℝ)) / 8

def eulerAt (w : W) : ℝ :=
  388857 / 10000000 * (4 * (readoutEightWindowHoleFour w : ℝ) - turnsAt w)

def spinAt (c : Bool) (w : W) : ℝ :=
  (if w 4 = 1 then (spinDual c (readoutEightWindowNeighborCount w 1).toNat : ℝ) / 10000000 else 0) +
    (437358 / 10000000 - Real.log 7) * boundary w / 2

omit [Fact (2 < L)] in
theorem sum_occupied (S : Finset TV) : (∑ x, occupied (word S x)) = S.card := by
  unfold occupied
  rw [← Int.cast_sum, CheckerboardNine.sum_occupied, Int.cast_natCast]

theorem sum_boundary (S : Finset TV) : (∑ x, boundary (word S x)) = supportBoundaryCount Γ S := by
  unfold boundary
  rw [← Int.cast_sum, CheckerboardNine.sum_boundary, Int.cast_natCast]

theorem sum_turns (S : Finset TV) :
    (∑ x, turnsAt (word S x)) = -4 * readoutEightTorusEuler S := by
  unfold turnsAt
  rw [← Finset.sum_div, Finset.sum_comm]
  change (∑ i : Fin 8, ∑ x, (readoutEightWindowTurn (CheckerboardNine.oriented S i x) : ℝ)) / 8 = _
  simp [CheckerboardNine.sum_turn]
  ring

theorem sum_eulerAt (S : Finset TV) :
    (∑ x, eulerAt (word S x)) = eulerCost S := by
  unfold eulerAt eulerCost
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_turns,
    ← Int.cast_sum, CheckerboardNine.sum_hole_four, Int.cast_natCast]
  ring

theorem occupied_neighbors (S : Finset TV) (x : TV) :
    (readoutEightWindowNeighborCount (word S x) 1).toNat = supportDegree Γ S x := by
  rw [CheckerboardNine.neighbor_count, Int.toNat_natCast, supportDegree]
  congr 1
  ext y
  simp [and_comm]

theorem sum_spinAt (c : TV → Bool) (S : Finset TV) :
    (∑ x, spinAt (c x) (word S x)) = spinSum c S + boundaryLog S := by
  have h (x : TV) : word S x 4 = 1 ↔ x ∈ S := by simp [readoutEightTorusWord]
  simp only [spinAt, h, occupied_neighbors, Finset.sum_add_distrib]
  rw [Fintype.sum_ite_mem, ← Finset.sum_div _ _ 2, ← Finset.mul_sum, sum_boundary]
  rfl

def polygonAt (u : ℝ) (w : W) :=
  boundary w * Real.log (739 / 2000) + turnsAt w / 4 * Real.log u -
    occupied w * Real.log (1 + u * (35118 / 1000000))

theorem sum_polygonAt {u : ℝ} (hu : 0 < u) (S : Finset TV) :
    (∑ x, polygonAt u (word S x)) = Real.log (polygonMass u S) := by
  simp only [polygonAt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, sum_turns, sum_boundary, sum_occupied]
  rw [polygonMass, readoutEightPolygonMass, Real.log_div (by positivity : (739 / 2000 : ℝ) ^ supportBoundaryCount Γ S *
      u ^ (-readoutEightTorusEuler S) ≠ 0) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_rpow hu]
  ring

abbrev StripTerms := Fin 12 → Bool → ReadoutEightWindow → ℝ

/-- In the manuscript the first row is the top row. Symmetry 2 reads
the window top to bottom. Symmetry 6 adds the anti-diagonal reflection. -/
def stripAt (f : StripTerms) (i : Fin 12) (c : Bool) (w : W) : ℝ :=
  (f i c (w ∘ readoutEightWindowSymmetry 2) + f i c (w ∘ readoutEightWindowSymmetry 6)) / 2

def stripScores (f : StripTerms) (he : 2 ∣ L) (phase : ZMod 2) : Strips L :=
  fun i S ↦ ∑ x, stripAt f i (whiteSite he phase x) (word S x)

def lawAt (f : StripTerms) (c : Bool) (w : W) : Fin 14 → ℝ :=
  Fin.cases (polygonAt (4 / 5) w)
    (Fin.cases (polygonAt (9 / 10) w) (fun i ↦ stripAt f i c w))

theorem sum_lawAt (f : StripTerms) (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) (i : Fin 14) :
    (∑ x, lawAt f (whiteSite he phase x) (word S x) i) =
      lawScore (stripScores f he phase) S i := by
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ ?_) j) i
  · exact sum_polygonAt (by norm_num : (0 : ℝ) < 4 / 5) S
  · exact sum_polygonAt (by norm_num : (0 : ℝ) < 9 / 10) S
  · rfl

def localLaw (f : StripTerms) (c : Bool) (w : W) :=
  ∑ i, lawAt f c w i * lawWeight i

theorem sum_localLaw (f : StripTerms) (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    (∑ x, localLaw f (whiteSite he phase x) (word S x)) =
      lawLog (stripScores f he phase) S := by
  unfold localLaw lawLog
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, sum_lawAt]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
