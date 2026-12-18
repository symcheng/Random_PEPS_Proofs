import PEPSProofs.AmplitudeFinitePowersQuarticEnergy
import PEPSProofs.AmplitudeFinitePowersLinear

/-! Unconditional original-law results for subquartic volume growth, including powers 1, 2 and 3. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
open Domain

def quarticError (n D : ℕ) : ℝ :=
  2 * (Real.exp (4 * ((n : ℝ) + 1) * ((2 : ℝ) ^ 676 * (D : ℝ)⁻¹ ^ 4)) - 1) +
    (2 : ℝ) ^ 38 * (D : ℝ)⁻¹ ^ 2

theorem Domain.quartic_bound (t : Domain L) {n : ℕ} (hn : t.size ≤ n) :
    (∫ x, t.P D x ∂law L D) ≤ quarticError n D := by
  unfold quarticError
  by_cases hL : 7 ≤ L
  · have : Fact (2 < L) := ⟨t.side⟩
    obtain ⟨w, hw⟩ := t.punctured
    rw [integral_congr_ae t.cavity]
    refine le_add_of_le_of_nonneg ((mean_cavity_le t.root_inactive).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) zero_le_two
    refine (quartic_energy D hL hw).trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.card_insert_of_notMem t.root_inactive, Nat.cast_add, Nat.cast_one]
    have h : (t.active.card : ℝ) ≤ n := by exact_mod_cast t.card_le.trans hn
    gcongr
  · refine le_add_of_nonneg_of_le
      (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))) ?_
    have hs := t.active_le.trans (Nat.pow_le_pow_left (by omega : L ≤ 6) 2)
    refine t.purity_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_right₀ (by norm_num) (by omega)

def Subquartic (m : ℕ → ℕ) : Prop :=
  Tendsto (fun D ↦ (m D : ℝ) / (D : ℝ) ^ 4) atTop (𝓝 0)

variable {m : ℕ → ℕ}

theorem Subquartic.vanish (hm : Subquartic m) :
    Tendsto (fun D ↦ quarticError (m D) D) atTop (𝓝 0) := by
  have hz : Tendsto (fun D : ℕ ↦ 4 * ((m D : ℝ) + 1) *
      ((2 : ℝ) ^ 676 * (D : ℝ)⁻¹ ^ 4)) atTop (𝓝 0) := by
    simp_rw [mul_assoc, mul_left_comm ((m _ : ℝ) + 1) ((2 : ℝ) ^ 676), add_mul, one_mul]
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 4 ≠ 0), add_zero, mul_zero]
      using ((Tendsto.add hm (inverse_dimension.pow 4)).const_mul ((2 : ℝ) ^ 676)).const_mul 4
  have ha := ((Real.continuous_exp.continuousAt.tendsto.comp hz).sub_const 1).const_mul 2
  have hb := (inverse_dimension.pow 2).const_mul ((2 : ℝ) ^ 38)
  simpa [quarticError] using ha.add hb

def Subquartic.majorant (hm : Subquartic m) : PurityMajorant m where
  err D := quarticError (m D) D
  nonneg _ := add_nonneg
    (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))))
    (by positivity)
  vanish := hm.vanish
  bound _ _ _ _ _ t hn := t.quartic_bound hn

/-- It now suffices to prove the corrected moment bounds above any
subquartic cutoff. The same error sequence works for the two geometries. -/
theorem Subquartic.replica (hm : Subquartic m) (h : ℕ) :
    ReplicaBounds h ↔ ReplicaOutside h (fun _ D _ _ t ↦ t.size ≤ m D) := by
  exact hm.majorant.replica h

theorem Subquartic.limits (hm : Subquartic m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ t : Domain L, t.size ≤ m D →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ m D →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε) := by
  filter_upwards [hm.majorant.uniform hε, hm.majorant.signed_uniform hε] with D ht hs
  exact fun L _ _ ↦ ⟨ht L, hs L⟩

theorem subquartic_powers (k : ℕ) {h : ℕ} (hh : h < 4) :
    Subquartic (fun D ↦ k * D ^ h) := by
  have ht : Tendsto (fun D : ℕ ↦ (k : ℝ) * ((D : ℝ)⁻¹ ^ (4 - h))) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt hh).ne', mul_zero]
      using (inverse_dimension.pow (4 - h)).const_mul (k : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with D hD
  push_cast
  have he : (D : ℝ) ^ 4 = D ^ h * (D : ℝ) ^ (4 - h) := by
    rw [← pow_add, Nat.add_sub_of_le hh.le]
  rw [he, inv_pow]
  field_simp

theorem subquartic_positive {h : ℕ} (hh : h < 4) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r) := by
  exact (subquartic_powers 4 hh).majorant.positive

end PEPSProofs.AmplitudeFinitePowers
