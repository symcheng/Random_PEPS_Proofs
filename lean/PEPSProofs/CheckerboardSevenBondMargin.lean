import PEPSProofs.CheckerboardSevenBondLaws

/-! Keep all 31 copies of the tolerance. Isolated holes, the deleted
root and the price of the cut bonds only change the constant and seam. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def shapeLog (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  spinSum (whiteSite he phase) S + boundaryLog S +
    coreLog (checkerboardSevenBlack he phase) (checkerboardSevenFaceHalo S)

def eulerCost (S : Finset TV) : ℝ :=
  4 * (388857 / 10000000) *
    (readoutEightTorusEuler S + (CheckerboardNine.isolatedHoles S).card)

def WindowBudget (he : 2 ∣ L) (phase : ZMod 2) (f : Strips L) : Prop :=
  ∀ (S : Finset TV), ((Γ).induce (S : Set TV)).Connected → 2 ≤ S.card →
    shapeLog he phase S ≤ lawLog f S +
      (-10960 / 10000000 + 25 / 1000000) * S.card + eulerCost S

def base : ℝ := 999 / 1000

def winding : ℝ := spinSeam * Real.exp 1

def front (K : ℝ) := rootPrice * Real.exp (3 / 4 * K + 2)

def shapePrice (K : ℝ) (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  rootPrice * spinSeam ^ (S.card / (L : ℝ)) *
    Real.exp (3 / 4 * K + 1 + shapeLog he phase S + 6 * S.card / 1000000)

theorem area_gap : -10960 / 10000000 + 31 / 1000000 < Real.log base := by
  have h := Real.log_le_sub_one_of_pos (by norm_num [base] : (0 : ℝ) < base⁻¹)
  rw [Real.log_inv] at h
  unfold base at *
  linarith only [h]

theorem tail_rates :
    0 < base ∧ base < Real.exp (-(1 / 2000)) ∧ Real.exp (-(1 / 2000)) < 1 := by
  refine ⟨by norm_num [base], ?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  exact lt_of_lt_of_le (by norm_num [base]) (Real.add_one_le_exp _)

theorem winding_one : 1 ≤ winding :=
  one_le_mul_of_one_le_of_one_le spinSeam_one (Real.one_le_exp zero_le_one)

theorem front_pos (K : ℝ) : 0 < front K := by
  unfold front rootPrice
  positivity

omit [Fact (2 < L)] in
theorem shape_pos (K : ℝ) (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    0 < shapePrice K he phase S := by
  have hs := zero_lt_one.trans_le spinSeam_one
  unfold shapePrice rootPrice
  positivity

theorem euler_cost_le (S : Finset TV) (hc : ((Γ).induce (S : Set TV)).Connected) :
    eulerCost S ≤ 1 + S.card / (L : ℝ) := by
  have h := CheckerboardNine.isolated_euler S hc
  rw [mul_div_assoc] at h
  unfold eulerCost
  linarith only [h, (by positivity : 0 ≤ S.card / (L : ℝ))]

theorem front_eq (K t : ℝ) (l n : ℕ) :
    rootPrice * spinSeam ^ (n / (l : ℝ)) *
      Real.exp (3 / 4 * K + 2 + t + Real.log base * n + n / (l : ℝ)) =
      front K * (base * winding ^ ((l : ℝ)⁻¹)) ^ n * Real.exp t := by
  have hw := zero_le_one.trans winding_one
  have hs := zero_le_one.trans spinSeam_one
  unfold front
  rw [mul_pow, ← Real.rpow_mul_natCast hw, mul_comm (l : ℝ)⁻¹, ← div_eq_mul_inv,
    winding, Real.mul_rpow hs (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos 1),
    Real.log_exp, one_mul, Real.exp_add, Real.exp_add, Real.exp_add _ t,
    mul_comm (Real.log base), Real.exp_nat_mul, Real.exp_log tail_rates.1]
  ring

theorem shape_point {he : 2 ∣ L} {phase : ZMod 2} {f : Strips L}
    (hw : WindowBudget he phase f) (K : ℝ) {v : TV} {n : ℕ} (hn : 2 ≤ n)
    (S : RootedTorusSupport v n) :
    shapePrice K he phase S.val ≤
      front K * (base * winding ^ ((L : ℝ)⁻¹)) ^ n * Real.exp (lawLog f S.val) := by
  have hk : 2 ≤ S.val.card := by rwa [S.property.2.1]
  have h := hw S.val S.property.2.2 hk
  have hu := euler_cost_le S.val S.property.2.2
  have hgap := mul_le_mul_of_nonneg_right area_gap.le (Nat.cast_nonneg (α := ℝ) S.val.card)
  have hs := zero_le_one.trans spinSeam_one
  rw [shapePrice, ← front_eq, S.property.2.1]
  rw [S.property.2.1] at h hu hgap
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold rootPrice; positivity)
  linarith only [h, hu, hgap]

theorem shape_size (hp : PolygonSeriesBound) {H : ℝ} (hH : 1 ≤ H)
    {he : 2 ∣ L} {phase : ZMod 2} {f : Strips L} (hf : StripCount f H)
    (hw : WindowBudget he phase f) (K : ℝ) (v : TV) (n : ℕ) (hn : 2 ≤ n) :
    (∑ S : RootedTorusSupport v n, shapePrice K he phase S.val) ≤
      front K * (contourPrefactor n *
        (base * (winding * lawSeam H) ^ ((L : ℝ)⁻¹)) ^ n) := by
  have hk := front_pos K
  have hb := tail_rates.1
  have hw₁ := zero_lt_one.trans_le winding_one
  refine (Finset.sum_le_sum fun S _ ↦ shape_point hw K hn S).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (law_mixture_sum hp hH hf v n hn) (by positivity)).trans_eq ?_
  rw [envelope, Real.mul_rpow hw₁.le (zero_le_one.trans (lawSeam_one hH))]
  simp only [mul_pow]
  ring

end PEPSProofs.ReadoutBorn.CheckerboardSeven
