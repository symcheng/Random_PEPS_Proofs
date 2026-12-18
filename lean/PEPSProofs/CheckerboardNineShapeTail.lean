import PEPSProofs.CheckerboardNineCharge
import PEPSProofs.CheckerboardContour
import PEPSProofs.ReadoutDeletionWideStep
import PEPSProofs.BiasConstantUniformTail

/-! Hole-weighted polygon summation with constants independent of the torus, root and radius. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

/-- The only numerical input to this summation step. It is discharged
by the exhaustive kernel check in the window module. -/
def WindowDecay : Prop :=
  ∀ {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (S : Finset (TorusVertex L L)),
    ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected → 2 ≤ S.card →
      windowFactor S ≤ (739 / 736) ^ 2 * (993 / 1000) ^ S.card

def tailConstant : ℝ := chargeConstant * (4 * (469 / 10000) / (75195 / 100000))

def seamBase : ℝ :=
  (16 * Real.exp 1) * ((46 / 125) ^ (-4 : ℝ) * (75195 / 100000) ^ (-2 : ℝ))

theorem seam_one : 1 ≤ seamBase := by
  unfold seamBase
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hz : 1 ≤ (46 / 125 : ℝ) ^ (-4 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
  have hu : 1 ≤ (75195 / 100000 : ℝ) ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) he)
    (one_le_mul_of_one_le_of_one_le hz hu)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem mass_bound (v : TV) (n : ℕ) :
    (∑ S : RootedTorusSupport v n, mass S.val) ≤
      (4 * (469 / 10000) / (75195 / 100000)) *
        (contourPrefactor n * (((46 / 125 : ℝ) ^ (-4 : ℝ) *
          (75195 / 100000 : ℝ) ^ (-2 : ℝ)) ^ ((L : ℝ)⁻¹)) ^ n) := by
  exact readoutEight_polygonMass_sum_le v n (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) checkerboard_polygon_tight.1 checkerboard_polygon_tight.2

theorem fixed_size (hw : WindowDecay) (v : TV) (n : ℕ) (hn : 2 ≤ n) :
    (∑ S : RootedTorusSupport v n, shapeCharge S.val) ≤
      tailConstant * (contourPrefactor n * (993 / 1000 * seamBase ^ ((L : ℝ)⁻¹)) ^ n) := by
  let A := chargeConstant * (993 / 1000 * (16 * Real.exp 1) ^ ((L : ℝ)⁻¹)) ^ n
  have hA : 0 < A := by unfold A chargeConstant; positivity
  have hc (S : RootedTorusSupport v n) : shapeCharge S.val ≤ A * mass S.val := by
    have hS := S.property.2.2
    have h := charge_of_decay S.val hS (hw S.val hS (by rwa [S.property.2.1]))
    rwa [S.property.2.1] at h
  refine (Finset.sum_le_sum fun S _ ↦ hc S).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mass_bound v n) hA.le).trans_eq ?_
  unfold A tailConstant seamBase
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 16 * Real.exp 1) (by positivity)]
  simp only [mul_pow]
  ring

/-- A support leaving a radius-R ball has at least R+2 sites, so the
size-two restriction causes no exception even at radius zero. -/
theorem tail_of_decay (hw : WindowDecay) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)]
      (v : TorusVertex m m) (R : ℕ),
      (∑ S ∈ exteriorRootComponents (torusGraph m m) (torusPrefixBall v R) v, shapeCharge S) ≤
        C * (995 / 1000) ^ R := by
  obtain ⟨K, hK, htail⟩ := BiasConstant.uniform_tail (base := 993 / 1000) (ρ := 995 / 1000)
    (by norm_num) (by norm_num) (by norm_num) seam_one
  have hA : 0 < tailConstant := by unfold tailConstant chargeConstant; positivity
  refine ⟨tailConstant * K, mul_pos hA hK, ?_⟩
  intro m _ _ _ v R
  refine (readoutExterior_sum_le_rooted_torus_sum v R shapeCharge
    (fun S ↦ (charge_pos S).le)).trans ?_
  rw [show Fintype.card (TorusVertex m m) = m * m by simp [TorusVertex]]
  refine (Finset.sum_le_sum fun n hn ↦ fixed_size hw v n
    ((by omega : 2 ≤ R + 2).trans (Finset.mem_Icc.mp hn).1)).trans ?_
  rw [← Finset.mul_sum, mul_assoc tailConstant]
  refine mul_le_mul_of_nonneg_left ((htail m (R + 2) (NeZero.pos m)).trans ?_) hA.le
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : R ≤ R + 2)) hK.le

end PEPSProofs.ReadoutBorn.CheckerboardNine
