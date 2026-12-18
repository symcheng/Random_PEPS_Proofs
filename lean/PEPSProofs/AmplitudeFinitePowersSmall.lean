import PEPSProofs.AmplitudeFinitePowersPuncture
import PEPSProofs.AmplitudeFinitePowersTaylor

/-! A constant auxiliary variable suffices whenever the original mean purity is small. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open Domain

theorem MomentEstimate.mono_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → ℝ} {n D h : ℕ} {C e e' : ℝ}
    (m : MomentEstimate μ P n D h C e) (he : e ≤ e') : MomentEstimate μ P n D h C e' := by
  obtain ⟨Z, hm⟩ := m
  refine ⟨Z, hm.purity_integrable, hm.purity_range, hm.second_integrable, hm.fourth_integrable,
    ?_, ?_, ?_⟩
  · exact le_trans (Real.exp_le_exp.mpr (neg_le_neg (add_le_add_left he _))) hm.second_lower
  · exact hm.fourth_upper.trans (Real.exp_le_exp.mpr (add_le_add_left he _))
  · exact hm.switched.trans (mul_le_mul_of_nonneg_right he (integral_nonneg fun _ ↦ sq_nonneg _))

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]

theorem Domain.unit_estimate (t : Domain L) {e C : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e)
    (hp : (∫ x, t.P D x ∂law L D) ≤ e) (h : ℕ) :
    MomentEstimate (law L D) (t.P D) t.size D h C e := by
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  refine ⟨fun _ ↦ 1, hi, hr, integrable_const _, integrable_const _, ?_, ?_, ?_⟩
  · simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (show 0 ≤ e + C * t.size / (D : ℝ) ^ h by positivity))
  · simpa using Real.one_le_exp_iff.mpr
      (show 0 ≤ e + C * t.size / (D : ℝ) ^ h by positivity)
  · simpa using hp

def ReplicaOutside (h : ℕ) (small : ∀ (L _D : ℕ) [NeZero L] [Fact (1 < L)], Domain L → Prop) : Prop :=
  ∃ (C : ℝ) (e : ℕ → ℝ), 0 < C ∧ (∀ᶠ D in atTop, 0 ≤ e D) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
      ¬small L D t → MomentEstimate (law L D) (t.P D) t.size D h C (e D)

theorem replica_iff_outside (h : ℕ)
    (small : ∀ (L _D : ℕ) [NeZero L] [Fact (1 < L)], Domain L → Prop)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hb' : ∀ D, 0 ≤ b D)
    (hs : ∀ (L D : ℕ) [NeZero L] [Fact (1 < L)] [NeZero D] (t : Domain L),
      small L D t → (∫ x, t.P D x ∂law L D) ≤ b D) :
    ReplicaBounds h ↔ ReplicaOutside h small := by
  constructor
  · rintro ⟨C, e, hc, he, ht, hm⟩
    refine ⟨C, e, hc, he, ht, ?_⟩
    filter_upwards [hm] with D hD
    exact fun L _ _ t _ ↦ hD L t
  rintro ⟨C, e, hc, he, ht, hm⟩
  refine ⟨C, fun D ↦ e D + b D, hc, he.mono fun D hn ↦ add_nonneg hn (hb' D),
    by simpa using ht.add hb, ?_⟩
  filter_upwards [hm, he, eventually_gt_atTop (0 : ℕ)] with D hd hn hD
  have : NeZero D := ⟨hD.ne'⟩
  intro L _ _ t
  by_cases ht : small L D t
  · exact t.unit_estimate hc.le (add_nonneg hn (hb' D)) ((hs L D t ht).trans
      (le_add_of_nonneg_left hn)) h
  · exact (hd L t ht).mono_error (le_add_of_nonneg_right (hb' D))

theorem replica_iff_large_side (h K : ℕ) :
    ReplicaBounds h ↔ ReplicaOutside h (fun L _ _ _ _ ↦ L ≤ K) := by
  refine replica_iff_outside h _ (fun D ↦ (2 : ℝ) ^ (K ^ 2 + 2) * (D : ℝ)⁻¹ ^ 2)
    ?_ (fun _ ↦ by positivity) ?_
  · simpa using (inverse_dimension.pow 2).const_mul ((2 : ℝ) ^ (K ^ 2 + 2))
  intro L D _ _ _ t hL
  refine t.purity_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right
    (t.active_le.trans (Nat.pow_le_pow_left hL 2)) _)

end PEPSProofs.AmplitudeFinitePowers
