import PEPSProofs.AmplitudeFinitePowersFreshProbe
import PEPSProofs.AmplitudeFinitePowersOrderFour

/-! Subsextic volume growth in the original law, including powers four and five. -/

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

def SmallBonds (D : ℕ) : Prop :=
  (D : ℝ)⁻¹ ≤ 1 / 2 ∧ markConstant * (D : ℝ)⁻¹ ^ 4 ≤ 1 / 2 ∧
    markConstant * (D : ℝ)⁻¹ ^ 6 ≤ 1 / 2

theorem smallBonds_eventually : ∀ᶠ D in atTop, SmallBonds D := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  have hp (k : ℕ) (hk : k ≠ 0) : ∀ᶠ D : ℕ in atTop, markConstant * (D : ℝ)⁻¹ ^ k ≤ 1 / 2 := by
    apply ((inverse_dimension.pow k).const_mul markConstant).eventually_le_const
    simpa only [zero_pow hk, mul_zero] using h
  exact (inverse_dimension.eventually_le_const h).and ((hp 4 (by decide)).and (hp 6 (by decide)))

def sexticError (n D : ℕ) : ℝ :=
  2 * (Real.exp (charge D 4 + ((n : ℝ) + 1) * charge D 6) * singletonFactor D - 1) +
    (2 : ℝ) ^ 38 * (D : ℝ)⁻¹ ^ 2

theorem sextic_main_nonneg (n D : ℕ) :
    0 ≤ 2 * (Real.exp (charge D 4 + ((n : ℝ) + 1) * charge D 6) * singletonFactor D - 1) := by
  refine mul_nonneg zero_le_two (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ?_ ?_))
  · exact Real.one_le_exp_iff.mpr (add_nonneg (charge_nonneg D 4)
      (mul_nonneg (by positivity) (charge_nonneg D 6)))
  · exact le_add_of_nonneg_right (by positivity)

theorem Domain.sextic_bound (t : Domain L) {n : ℕ} (hn : t.size ≤ n) (hd : SmallBonds D) :
    (∫ x, t.P D x ∂law L D) ≤ sexticError n D := by
  unfold sexticError
  by_cases hL : 7 ≤ L
  · have : Fact (2 < L) := ⟨t.side⟩
    obtain ⟨w, hw⟩ := t.punctured
    rw [integral_congr_ae t.cavity]
    refine le_add_of_le_of_nonneg ((mean_cavity_rescaled t.root_inactive).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) zero_le_two
    have hs := singletonFactor_pos D
    refine (div_le_iff₀ (pow_pos hs _)).mpr ((peeled_energy hL hd.1 hd.2.1 hd.2.2 hw).trans ?_)
    rw [Finset.card_insert_of_notMem t.root_inactive, Nat.cast_add, Nat.cast_one,
      pow_succ', mul_assoc]
    have h : (t.active.card : ℝ) ≤ n := by exact_mod_cast t.card_le.trans hn
    have hc := charge_nonneg D 6
    gcongr
  · refine le_add_of_nonneg_of_le (sextic_main_nonneg _ _) ?_
    have hs := t.active_le.trans (Nat.pow_le_pow_left (by omega : L ≤ 6) 2)
    refine t.purity_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_right₀ (by norm_num) (by omega)

def Subsextic (m : ℕ → ℕ) : Prop :=
  Tendsto (fun D ↦ (m D : ℝ) / (D : ℝ) ^ 6) atTop (𝓝 0)

variable {m : ℕ → ℕ}

theorem Subsextic.vanish (hm : Subsextic m) :
    Tendsto (fun D ↦ sexticError (m D) D) atTop (𝓝 0) := by
  have hz : Tendsto (fun D : ℕ ↦ ((m D : ℝ) + 1) * charge D 6) atTop (𝓝 0) := by
    simp_rw [charge, mul_left_comm ((m _ : ℝ) + 1) (2 * markConstant), add_mul, one_mul]
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 6 ≠ 0), add_zero, mul_zero]
      using (Tendsto.add hm (inverse_dimension.pow 6)).const_mul (2 * markConstant)
  have h4 := (inverse_dimension.pow 4).const_mul (2 * markConstant)
  have he := Real.continuous_exp.continuousAt.tendsto.comp (h4.add hz)
  have ha := ((he.mul ((inverse_dimension.pow 4).const_add 1)).sub_const 1).const_mul 2
  have hb := (inverse_dimension.pow 2).const_mul ((2 : ℝ) ^ 38)
  simpa [sexticError, singletonFactor, charge, Function.comp_def] using ha.add hb

open scoped Classical in
def Subsextic.majorant (hm : Subsextic m) : PurityMajorant m where
  err D := if SmallBonds D then sexticError (m D) D else 1
  nonneg D := by
    split
    · exact add_nonneg (sextic_main_nonneg _ _) (by positivity)
    · exact zero_le_one
  vanish := hm.vanish.congr' (smallBonds_eventually.mono fun D hd ↦ (ite_eq_left hd).symm)
  bound L D _ _ _ t hn := by
    split
    · exact t.sextic_bound hn ‹_›
    · obtain ⟨hi, hr⟩ := t.purity (D := D)
      simpa using integral_mono_ae hi (integrable_const (1 : ℝ)) (hr.mono fun _ h ↦ h.2)

theorem Subsextic.replica (hm : Subsextic m) (h : ℕ) :
    ReplicaBounds h ↔ ReplicaOutside h (fun _ D _ _ t ↦ t.size ≤ m D) := by
  exact hm.majorant.replica h

theorem Subsextic.limits (hm : Subsextic m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ t : Domain L, t.size ≤ m D →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ m D →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε) := by
  filter_upwards [hm.majorant.uniform hε, hm.majorant.signed_uniform hε] with D ht hs
  exact fun L _ _ ↦ ⟨ht L, hs L⟩

theorem subsextic_powers (k : ℕ) {h : ℕ} (hh : h < 6) :
    Subsextic (fun D ↦ k * D ^ h) := by
  have ht : Tendsto (fun D : ℕ ↦ (k : ℝ) * ((D : ℝ)⁻¹ ^ (6 - h))) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt hh).ne', mul_zero]
      using (inverse_dimension.pow (6 - h)).const_mul (k : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with D hD
  push_cast
  have he : (D : ℝ) ^ 6 = D ^ h * (D : ℝ) ^ (6 - h) := by
    rw [← pow_add, Nat.add_sub_of_le hh.le]
  rw [he, inv_pow]
  field_simp

theorem subsextic_positive {h : ℕ} (hh : h < 6) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r) := by
  exact (subsextic_powers 4 hh).majorant.positive

/-- All conclusions of amp:thm:finitepowers at the first four positive orders.
The full manuscript quantifies over every positive integer. -/
theorem finite_powers_through_four (h : ℕ) (hh : h ∈ Set.Icc 1 4) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℕ, 576 ≤ D →
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
        let b := c * Real.exp (-C * t.size / (D : ℝ) ^ h)
        b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D) ∧
    (∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ t : Domain L, t.size ≤ D ^ h →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ D ^ h →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε) := by
  have h6 : h < 6 := Nat.lt_of_le_of_lt hh.2 (by decide)
  refine ⟨exponential_through_four hh.2, subsextic_positive h6, ?_⟩
  intro ε hε
  simpa only [one_mul] using (subsextic_powers 1 h6).limits hε

end PEPSProofs.AmplitudeFinitePowers
