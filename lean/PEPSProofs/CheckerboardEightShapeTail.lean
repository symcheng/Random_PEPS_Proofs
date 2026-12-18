import PEPSProofs.CheckerboardEightMargin
import PEPSProofs.CheckerboardEightSampling
import PEPSProofs.BiasConstantUniformTail
import PEPSProofs.ReadoutDeletionWideStep

/-! Reduce exponential decay for both sampling guarantees to one deterministic
colored window comparison. The constants do not depend on the side length. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def shapeLog (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  totalCost he phase S + (premium - Real.log 8) * supportBoundaryCount Γ S / 2 +
    neighborhoodLog Γ (permitted he phase) (closedSupportNeighborhood Γ S)

/-- The outstanding deterministic claim, for connected supports of size at least two. -/
def WindowBound : Prop :=
  ∀ {k : ℕ} [NeZero k] [Fact (1 < k)] [Fact (2 < k)] (he : 2 ∣ k) (phase : ZMod 2)
    (S : Finset (TorusVertex k k)), ((torusGraph k k).induce (S : Set (TorusVertex k k))).Connected →
      2 ≤ S.card → shapeLog he phase S ≤ lawLog he phase S + area * S.card + eulerCharge S

def prefactor : ℝ := 42 ^ (1 / 2 : ℝ) * Real.exp 1

def winding : ℝ := 8192 * Real.exp 1

def decay : ℝ := Real.exp (-9 / 10000)

def rate : ℝ := Real.exp (-1 / 2000)

theorem rates : 0 < decay ∧ decay < rate ∧ rate < 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by norm_num),
    Real.exp_lt_one_iff.mpr (by norm_num)⟩

theorem winding_one : 1 ≤ winding := by
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by norm_num))

theorem prefactor_eq (k n : ℕ) :
    42 ^ (1 / 2 : ℝ) * 8192 ^ ((n : ℝ) / k) *
      Real.exp (1 + (n : ℝ) / k + (-9 / 10000 : ℝ) * n) =
      prefactor * (decay * winding ^ ((k : ℝ)⁻¹)) ^ n := by
  unfold prefactor decay winding
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), mul_comm (k : ℝ)⁻¹, ← div_eq_mul_inv,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8192) (by positivity),
    Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, Real.exp_add, Real.exp_add,
    mul_comm (-9 / 10000 : ℝ), Real.exp_nat_mul]
  ring

theorem weighted_shape (hw : WindowBound) (he : 2 ∣ L) (phase : ZMod 2)
    {v : TV} {n : ℕ} (hn : 2 ≤ n) (S : RootedTorusSupport v n) :
    shapeCharge he phase S.val ≤
      prefactor * (decay * winding ^ ((L : ℝ)⁻¹)) ^ n * mixture he phase S.val := by
  have hc := hw he phase S.val S.property.2.2 (by rwa [S.property.2.1])
  rw [S.property.2.1] at hc
  have h := (Real.exp_le_exp.mpr hc).trans (law_decay he phase S)
  unfold shapeLog at h
  rw [shapeCharge, price, S.property.2.1, mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add, ← prefactor_eq, mul_assoc _ (Real.exp _) (mixture he phase S.val)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem size_sum (hw : WindowBound) (he : 2 ∣ L) (phase : ZMod 2)
    (v : TV) (n : ℕ) (hn : 2 ≤ n) :
    (∑ S : RootedTorusSupport v n, shapeCharge he phase S.val) ≤
      prefactor * (contourPrefactor n * (decay * (winding * polygonSeam) ^ ((L : ℝ)⁻¹)) ^ n) := by
  have hp : 0 < prefactor := by unfold prefactor; positivity
  have hd := rates.1
  have hw₁ := zero_lt_one.trans_le winding_one
  refine (Finset.sum_le_sum fun S _ ↦ weighted_shape hw he phase hn S).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mixture_sum he phase v n) (by positivity)).trans_eq ?_
  rw [envelope, Real.mul_rpow hw₁.le (zero_le_one.trans seam_one)]
  simp only [mul_pow]
  ring

theorem tail_of_window (hw : WindowBound) : ∃ A : ℝ, 0 < A ∧ Tail A rate := by
  obtain ⟨K, hK, htail⟩ := BiasConstant.uniform_tail rates.1 rates.2.1 rates.2.2
    (one_le_mul_of_one_le_of_one_le winding_one seam_one)
  have hp : 0 < prefactor := by unfold prefactor; positivity
  refine ⟨prefactor * K, mul_pos hp hK, ?_⟩
  intro m _ _ _ he phase v r _
  refine (readoutExterior_sum_le_rooted_torus_sum v r (shapeCharge he phase)
    (fun S ↦ (shape_pos he phase S).le)).trans ?_
  rw [show Fintype.card (TorusVertex m m) = m * m by simp [TorusVertex]]
  refine (Finset.sum_le_sum fun n hn ↦ size_sum hw he phase v n
    ((by omega : 2 ≤ r + 2).trans (Finset.mem_Icc.mp hn).1)).trans ?_
  rw [← Finset.mul_sum, mul_assoc prefactor]
  refine mul_le_mul_of_nonneg_left ((htail m (r + 2) (NeZero.pos m)).trans ?_) hp.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (rates.1.trans rates.2.1).le
    rates.2.2.le (by omega : r ≤ r + 2)) hK.le

theorem joint_of_window (hs : Checked) (ht : SmallChecked) (hD : 8 ≤ D)
    (hw : WindowBound) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n D 2
          {v | checkerboardSevenBlack he phase v = true} C β := by
  obtain ⟨A, hA, htail⟩ := tail_of_window hw
  exact joint_of_tail hs ht hD hA (rates.1.trans rates.2.1) rates.2.2 htail

end PEPSProofs.ReadoutBorn.CheckerboardEight
