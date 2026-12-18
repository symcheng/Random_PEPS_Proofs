import PEPSProofs.DenseBathDeletionPlan
import PEPSProofs.DenseBathMixedCost
import PEPSProofs.DenseBathRowStep
import PEPSProofs.DenseBathSpin

/-! The localized cavity bound with the root skipped in the target. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The general box bound uses eighth moments. The checkerboard proof
pairs physical rows and needs only fifth inverse moments. -/
def DenseBathSpinRule.order : DenseBathSpinRule → ℕ
  | .ordinary => 8
  | .gauged => 5

def DenseBathSpinRule.cavity : DenseBathSpinRule → ℕ → ℝ → ℝ → ℝ
  | .ordinary, _ => denseBathCavity
  | .gauged, q => fun d _ ↦ RowPair.cavity q d

theorem DenseBathSpinRule.five_le (rule : DenseBathSpinRule) : 5 ≤ rule.order := by
  cases rule <;> decide

theorem DenseBathSpinRule.one_le_cavity (rule : DenseBathSpinRule) {q : ℕ} (_hq : 2 ≤ q)
    {d s : ℝ} (hd : (rule.order : ℝ) < d) (hs : 0 ≤ s) : 1 ≤ rule.cavity q d s := by
  cases rule <;> norm_num [DenseBathSpinRule.order, DenseBathSpinRule.cavity] at hd ⊢
  · exact denseBath_cavity_one_le hd hs
  · exact RowPair.cavity_ge_one hd q

theorem DenseBathSpinRule.cavity_anti (rule : DenseBathSpinRule) {q : ℕ} (hq : 2 ≤ q)
    {d e s : ℝ} (hd : (rule.order : ℝ) < d) (he : d ≤ e) (hs : 0 ≤ s) :
    rule.cavity q e s ≤ rule.cavity q d s := by
  cases rule <;> norm_num [DenseBathSpinRule.order, DenseBathSpinRule.cavity] at hd ⊢
  · exact denseBath_cavity_antitone hd he hs
  · exact RowPair.cavity_antitone (by omega) hd he

/-- Actual conditional deletion bound on the common closed register. -/
theorem DenseBathSpinRule.step (rule : DenseBathSpinRule) {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p q : ℕ}
    (hq : 2 ≤ q) (hqp : q ≤ p) (hD : D ≠ 0)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    (hd : rule.order < D ^ S.card) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      ENNReal.ofReal (rule.cavity q (D ^ S.card : ℕ) s) ^ l := by
  cases rule with
  | ordinary => exact denseBath_cavityStep_ae hD (by omega) H K y a X U v hv S hS hd hs hs₁
  | gauged => exact RowPair.step_ae hq hqp hD H K y a X U v hv S hS hd hs hs₁

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Integrate the actual tilted cavity ratios using the signed Gamma
bounds in the common opened-neighborhood deletion order. -/
theorem denseBath_cavity_lintegral_le (rule : DenseBathSpinRule) {q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hD : rule.order < D) (hp : 1 < p)
    (S X H K : Finset (TorusVertex L L)) (y : H → Fin p) (a : K → Fin p)
    (r : TorusVertex L L) (hr : r ∈ S) (hrX : r ∉ X)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let G := torusGraph L L
    let W := closedSupportNeighborhood G S
    let b := supportBoundaryCount G S
    let l := 2 / (2 - s)
    let C₀ := denseBathRootCost (denseBathRootPair hp hs hs₁)
    let C₁ := ENNReal.ofReal (rule.cavity q D s / rule.cavity q ((D : ℝ) ^ 2) s) ^ l
    let C₂ := ENNReal.ofReal (rule.cavity q ((D : ℝ) ^ 2) s) ^ l
    (∫⁻ z, bornSupportExteriorDensity H y S z *
      bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) (2 * s * l) l z
        ∂gaussianGraphLaw G D p) ≤
      C₀ * (C₁ ^ ((b : ℝ) / 2 + 4 + 12 * (S.card : ℝ) / L) * C₂ ^ (S.card + b)) := by
  intro G W b l C₀ C₁ C₂
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let c (v : TorusVertex L L) (_ : Finset (TorusVertex L L)) (T : Finset (IncidentEdge G v)) : ℝ≥0∞ :=
    if T.card = 0 then if v ∈ X then ⊤ else C₀ else ENNReal.ofReal (rule.cavity q (D ^ T.card : ℕ) s) ^ l
  have hl : 0 ≤ l := div_nonneg (by norm_num) (by linarith)
  have hOrd := rule.five_le
  have hD₀ : D ≠ 0 := by omega
  have hD' : (rule.order : ℝ) < D := by exact_mod_cast hD
  have h5 : (5 : ℝ) ≤ rule.order := by exact_mod_cast hOrd
  have hD₂ : (rule.order : ℝ) < (D : ℝ) ^ 2 := by nlinarith
  have hCharge (d : ℝ) (hd : (rule.order : ℝ) < d) : 1 ≤ ENNReal.ofReal (rule.cavity q d s) ^ l := by
    calc
      1 = (1 : ℝ≥0∞) ^ l := (ENNReal.one_rpow _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (rule.one_le_cavity hq hd hs)) hl
  have h₂ := zero_lt_one.trans_le (rule.one_le_cavity hq hD₂ hs)
  have h₁ : 1 ≤ rule.cavity q D s / rule.cavity q ((D : ℝ) ^ 2) s :=
    (one_le_div h₂).mpr (rule.cavity_anti hq hD' (by nlinarith) hs)
  have hC₁ : 1 ≤ C₁ := by
    rw [← ENNReal.one_rpow l]
    exact ENNReal.rpow_le_rpow (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h₁) hl
  refine denseBath_weightedDeletion_lintegral_le (by omega : 5 ≤ D) hp S X H K y a r hr hS
    (2 * s * l) l c C₀ C₁ C₂ (by simp [c, hrX]) hC₁ (hCharge _ hD₂) ?_ ?_ ?_
  · intro v U T _ _ hT
    rw [show C₁ * C₂ = ENNReal.ofReal (rule.cavity q D s) ^ l by
      unfold C₁ C₂
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hl, ← ENNReal.ofReal_mul (zero_le_one.trans h₁),
        div_mul_cancel₀ _ h₂.ne']]
    simp only [c, hT, Nat.one_ne_zero, ite_false, pow_one, le_refl]
  · intro v U T _ _ hT
    have hPower : (D : ℝ) ^ 2 ≤ (D ^ T.card : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < D) hT
    simpa only [c, ite_eq_right (by omega : T.card ≠ 0), C₂] using
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (rule.cavity_anti hq hD₂ hPower hs)) hl
  · intro v U hv T hT
    by_cases hZero : T.card = 0
    · by_cases hvX : v ∈ X
      · filter_upwards [] with z
        simp only [c, hZero, ite_true, ite_eq_left hvX, le_top]
      · simpa only [c, hZero, ite_true, ite_eq_right hvX] using
          (denseBath_rootStep_ae hD₀ hp H K y a X U v hv hvX hs hs₁)
    · have hd : rule.order < D ^ T.card := by
        calc
          rule.order < D ^ 1 := by simpa using hD
          _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < D) (by omega)
      simpa only [c, ite_eq_right hZero] using
        (rule.step hq hqp hD₀ H K y a X U v hv T hT hd hs hs₁.le)

end PEPSProofs.ReadoutBorn
