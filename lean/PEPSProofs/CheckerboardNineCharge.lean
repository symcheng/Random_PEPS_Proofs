import PEPSProofs.CheckerboardNinePacking
import PEPSProofs.CheckerboardNineWindowSum

/-! The shape tariff before charging the initial square and the two inverse moments. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def shapeCharge (S : Finset TV) : ℝ :=
  packed L S.card (supportBoundaryCount Γ S) * Real.exp
    (feeLog S.card (neighborhoodRing Γ S).card (supportBoundaryCount Γ S) (ringEdges S)
      (readoutEightTrueLeafCount S))

def mass (S : Finset TV) : ℝ :=
  readoutEightPolygonMass (46 / 125) (75195 / 100000) (469 / 10000) readoutEightTorusEuler S

def chargeConstant : ℝ :=
  47 ^ (1 / 2 : ℝ) * Real.exp 1 * (739 / 736) ^ 2

theorem penalty_bound (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected) :
    penalty S ≤ 1 + (S.card : ℝ) / L := by
  have h₁ := isolated_euler S hS
  have h₂ := exterior_loss S hS
  have h₃ : 0 ≤ (S.card : ℝ) / L := by positivity
  unfold penalty
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

theorem packed_eq (k n b : ℕ) :
    packed k n b = 47 ^ (1 / 2 : ℝ) * 16 ^ ((n : ℝ) / k) * Real.exp (spinLog n b) := by
  have hr : ratio = 1073411 / 1180314 := by norm_num [ratio, price, rowNumerator]
  have hp : price 2 = 1180314 / 1000000 := by norm_num [price, rowNumerator]
  have ha : physical 2 = 700982 / 1000000 := by norm_num [physical, rankNumerator]
  unfold packed spinLog
  rw [hr, hp, ha, Real.exp_add, Real.exp_sub, Real.exp_add]
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 9)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1180314 / 1000000),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1073411 / 1180314),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 700982 / 1000000)]
  ring

omit [Fact (2 < L)] in
theorem polygon_eq (S : Finset TV) :
    Real.exp (polygonLog S.card (supportBoundaryCount Γ S) (readoutEightTorusEuler S)) =
      mass S * (739 / 736) ^ supportBoundaryCount Γ S *
        ((1 + (75195 / 100000) * (469 / 10000)) /
          (1 + (75195 / 100000) * (35118 / 1000000))) ^ S.card := by
  unfold polygonLog mass readoutEightPolygonMass
  rw [Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 75195 / 100000),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 75195 / 100000),
    mul_comm (readoutEightTorusEuler S), div_pow _ _ S.card]
  rw [show (3695 / 10000 : ℝ) = 46 / 125 * (739 / 736) by norm_num, mul_pow]
  field_simp

def windowFactor (S : Finset TV) : ℝ :=
  (976 / 1000 : ℝ) ^ S.card * Real.exp (∑ x, score (readoutEightTorusWord S x)) *
    (739 / 736) ^ supportBoundaryCount Γ S *
    ((1 + (75195 / 100000) * (469 / 10000)) /
      (1 + (75195 / 100000) * (35118 / 1000000))) ^ S.card

theorem shape_eq (S : Finset TV) :
    shapeCharge S = 47 ^ (1 / 2 : ℝ) * 16 ^ ((S.card : ℝ) / L) * mass S *
      windowFactor S * Real.exp (penalty S) := by
  unfold shapeCharge windowFactor
  rw [packed_eq, mul_assoc, ← Real.exp_add, window_identity S,
    Real.exp_add, Real.exp_add, Real.exp_add, polygon_eq, Real.exp_nat_mul,
    Real.exp_log (by norm_num)]
  ring

omit [Fact (2 < L)] in
theorem mass_pos (S : Finset TV) : 0 < mass S := by
  unfold mass readoutEightPolygonMass
  positivity

omit [Fact (2 < L)] in
theorem charge_pos (S : Finset TV) : 0 < shapeCharge S := by
  exact mul_pos (packed_pos _ _ _) (Real.exp_pos _)

theorem charge_of_decay (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected)
    (hw : windowFactor S ≤ (739 / 736) ^ 2 * (993 / 1000) ^ S.card) :
    shapeCharge S ≤ chargeConstant *
      (993 / 1000 * (16 * Real.exp 1) ^ ((L : ℝ)⁻¹)) ^ S.card * mass S := by
  have hm := mass_pos S
  have he := Real.exp_le_exp.mpr (penalty_bound S hS)
  rw [shape_eq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) he
    (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [Real.exp_add, mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (L : ℝ)⁻¹ * S.card = (S.card : ℝ) / L by rw [mul_comm, div_eq_mul_inv],
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, one_mul]
  unfold chargeConstant
  ring

theorem order_le_charge {X S C : Finset TV}
    (hX : ∀ u ∈ X, ∀ w ∈ X, ¬(Γ).Adj u w) (hSC : S ⊆ C)
    (hCW : C ⊆ closedSupportNeighborhood Γ S)
    (hLeaves : ∀ v ∈ closedSupportNeighborhood Γ S \ C,
      readoutEightEarlierDegree Γ (closedSupportNeighborhood Γ S) v = 1) :
    let T := closedSupportNeighborhood Γ S \ C
    packed L S.card (supportBoundaryCount Γ S) *
      orderFee C.card (supportBoundaryCount Γ C) (C ∩ X).card T.card (T ∩ X).card ≤ shapeCharge S := by
  intro T
  exact mul_le_mul_of_nonneg_left (fee_of_core hX hSC hCW hLeaves) (packed_pos _ _ _).le

end PEPSProofs.ReadoutBorn.CheckerboardNine
