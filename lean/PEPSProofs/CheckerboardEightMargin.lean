import PEPSProofs.CheckerboardEightLaws
import PEPSProofs.CheckerboardNineEuler

/-! The weaker polygon constants already verified for the torus still leave a
strict area margin after all rounding, perimeter and isolated-hole allowances. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

/-- Per-site allowance for 25 windows, one spin and at most five core operations. -/
def area : ℝ := -154838 / 10000000 + 31 / 1000000

def seriesRatio (u : ℝ) : ℝ :=
  (1 + u * (469 / 10000)) / (1 + u * (35118 / 1000000))

def adjustment (n b : ℕ) (u : ℝ) : ℝ :=
  b * Real.log (739 / 736) + n * Real.log (seriesRatio u)

def overhead (n b : ℕ) : ℝ :=
  (5333746 / 10000000) * adjustment n b (7 / 10) +
  (3514624 / 10000000) * adjustment n b (3 / 4)

theorem log_bounds :
    Real.log (739 / 736) ≤ 408 / 100000 ∧
    Real.log (seriesRatio (7 / 10)) ≤ 805 / 100000 ∧
    Real.log (seriesRatio (3 / 4)) ≤ 861 / 100000 := by
  unfold seriesRatio
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

theorem area_margin (n b : ℕ) (hb : b ≤ 2 * n + 2) :
    area * n + overhead n b ≤ 1 / 125 + (-9 / 10000 : ℝ) * n := by
  have h : (b : ℝ) ≤ 2 * n + 2 := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_left log_bounds.1 (Nat.cast_nonneg (α := ℝ) b)
  have h₂ := mul_le_mul_of_nonneg_left log_bounds.2.1 (Nat.cast_nonneg (α := ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_left log_bounds.2.2 (Nat.cast_nonneg (α := ℝ) n)
  unfold area overhead adjustment
  linarith only [h, h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) n]

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def eulerCharge (S : Finset TV) : ℝ :=
  4 * (450079 / 10000000) * (readoutEightTorusEuler S + (CheckerboardNine.isolatedHoles S).card)

theorem margin {v : TV} {n : ℕ} (S : RootedTorusSupport v n) :
    area * n + overhead n (supportBoundaryCount Γ S.val) + eulerCharge S.val ≤
      1 + (n : ℝ) / L + (-9 / 10000 : ℝ) * n := by
  have hp := area_margin n _ (torusSupport_boundary_le_twice_card_add_two S)
  have he := CheckerboardNine.isolated_euler S.val S.property.2.2
  rw [S.property.2.1] at he
  have h : 0 ≤ (n : ℝ) / L := by positivity
  unfold eulerCharge
  simp only [div_eq_mul_inv] at he h ⊢
  linarith only [hp, he, h]

def polygonLog (S : Finset TV) (u : ℝ) : ℝ :=
  (supportBoundaryCount Γ S : ℝ) * Real.log (739 / 2000) - readoutEightTorusEuler S * Real.log u -
    (S.card : ℝ) * Real.log (1 + u * (35118 / 1000000))

omit [Fact (2 < L)] in
theorem polygon_log (S : Finset TV) {u : ℝ} (hu : 0 < u) :
    polygonLog S u = Real.log (polygon u S) + adjustment S.card (supportBoundaryCount Γ S) u := by
  unfold polygonLog polygon readoutEightPolygonMass adjustment seriesRatio
  rw [Real.log_div (by positivity) (by positivity : (1 + u * (469 / 10000)) ^ S.card ≠ 0),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow hu, Real.log_pow,
    Real.log_div (by positivity : (1 + u * (469 / 10000)) ≠ 0) (by positivity)]
  rw [show (739 / 2000 : ℝ) = 46 / 125 * (739 / 736) by norm_num,
    Real.log_mul (by norm_num : (46 / 125 : ℝ) ≠ 0) (by norm_num)]
  ring

def lawLog (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  (883175 / 10000000) * Real.log (siteMass Γ (fun _ ↦ 1 / 2) S) +
  (268455 / 10000000) * Real.log (siteMass Γ (bias he phase) S) +
  (5333746 / 10000000) * polygonLog S (7 / 10) +
  (3514624 / 10000000) * polygonLog S (3 / 4)

omit [Fact (2 < L)] in
theorem law_log (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    lawLog he phase S = (∑ i, exponent i * Real.log (lawMass he phase S i)) +
      overhead S.card (supportBoundaryCount Γ S) := by
  unfold lawLog
  rw [polygon_log S (by norm_num : (0 : ℝ) < 7 / 10),
    polygon_log S (by norm_num : (0 : ℝ) < 3 / 4)]
  simp [Fin.sum_univ_succ, exponent, lawMass, overhead]
  ring

theorem law_decay (he : 2 ∣ L) (phase : ZMod 2) {v : TV} {n : ℕ} (S : RootedTorusSupport v n) :
    Real.exp (lawLog he phase S.val + area * n + eulerCharge S.val) ≤
      Real.exp (1 + (n : ℝ) / L + (-9 / 10000 : ℝ) * n) * mixture he phase S.val := by
  rw [law_log, S.property.2.1, ← log_mixture, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [margin S])

end PEPSProofs.ReadoutBorn.CheckerboardEight
