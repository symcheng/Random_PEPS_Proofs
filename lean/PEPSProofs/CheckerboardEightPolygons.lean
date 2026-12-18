import PEPSProofs.CheckerboardContour
import PEPSProofs.ReadoutDeletionEightShapeEulerPlanar

/-! Use one majorant for the two polygon laws and for the site laws. The perimeter
and hole-series constants are those of the existing torus contour certificate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def polygon (u : ℝ) (S : Finset TV) : ℝ :=
  readoutEightPolygonMass (46 / 125) u (469 / 10000) readoutEightTorusEuler S

def loss (u : ℝ) : ℝ := (46 / 125) ^ (-4 : ℝ) * u ^ (-2 : ℝ)

def polygonSeam : ℝ := max (loss (7 / 10)) (loss (3 / 4))

def envelope (k n : ℕ) : ℝ := contourPrefactor n * (polygonSeam ^ ((k : ℝ)⁻¹)) ^ n

theorem seam_one : 1 ≤ polygonSeam := by
  refine le_trans ?_ (le_max_left _ _)
  unfold loss
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num))
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num))

theorem envelope_one (k n : ℕ) : 1 ≤ envelope k n := by
  unfold envelope contourPrefactor
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))
    (one_le_pow₀ (Real.one_le_rpow seam_one (by positivity)))

theorem polygon_sum (v : TV) (n : ℕ) {u : ℝ} (hu : u = 7 / 10 ∨ u = 3 / 4) :
    ∑ S : RootedTorusSupport v n, polygon u S.val ≤ envelope L n := by
  have h0 : 0 < u := by rcases hu with h | h <;> norm_num [h]
  have h1 : u ≤ 1 := by rcases hu with h | h <;> norm_num [h]
  have hp : 4 * (469 / 10000) / u ≤ 1 := by rcases hu with h | h <;> norm_num [h]
  have hle : loss u ≤ polygonSeam := by
    rcases hu with rfl | rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  have hn : 0 ≤ loss u := by unfold loss; positivity
  refine (readoutEight_polygonMass_sum_le v n (by norm_num) (by norm_num) h0 h1
    checkerboard_polygon_tight.1 checkerboard_polygon_tight.2).trans ?_
  have hc : 0 ≤ contourPrefactor n := by unfold contourPrefactor; positivity
  refine (mul_le_of_le_one_left (by positivity) hp).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow hn hle (by positivity)) n) hc

end PEPSProofs.ReadoutBorn.CheckerboardEight
