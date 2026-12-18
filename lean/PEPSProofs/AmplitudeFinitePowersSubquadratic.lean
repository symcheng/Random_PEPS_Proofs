import PEPSProofs.AmplitudeFinitePowersGridEnergy
import PEPSProofs.AmplitudeFinitePowersSmall

/-! Uniform purity and trace estimates at every volume scale o(D²), without a replica assumption. -/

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

/-- Mean purity bound under the original Gaussian law for either geometry. -/
def gridError (n D : ℕ) : ℝ :=
  2 * (Real.exp (4 * ((n : ℝ) + 1) * ((D : ℝ)⁻¹ ^ 2)) - 1)

theorem Domain.grid_bound (t : Domain L) {n : ℕ} (hn : t.size ≤ n) :
    (∫ x, t.P D x ∂law L D) ≤ gridError n D := by
  have : Fact (2 < L) := ⟨t.side⟩
  obtain ⟨w, hw⟩ := t.punctured
  rw [integral_congr_ae t.cavity]
  refine (mean_cavity_le t.root_inactive).trans ?_
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) zero_le_two
  refine (grid_energy D hw).trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.card_insert_of_notMem t.root_inactive, Nat.cast_add, Nat.cast_one]
  have h : (t.active.card : ℝ) ≤ n := by exact_mod_cast t.card_le.trans hn
  gcongr

def Subquadratic (m : ℕ → ℕ) : Prop :=
  Tendsto (fun D ↦ (m D : ℝ) / (D : ℝ) ^ 2) atTop (𝓝 0)

variable {m : ℕ → ℕ}

theorem Subquadratic.vanish (hm : Subquadratic m) :
    Tendsto (fun D ↦ gridError (m D) D) atTop (𝓝 0) := by
  have hz : Tendsto (fun D : ℕ ↦ 4 * ((m D : ℝ) + 1) * ((D : ℝ)⁻¹ ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_assoc, add_mul, one_mul, div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0),
      add_zero, mul_zero] using (Tendsto.add hm (inverse_dimension.pow 2)).const_mul 4
  simpa [gridError] using ((Real.continuous_exp.continuousAt.tendsto.comp hz).sub_const 1).const_mul 2

/-- A single deterministic error sequence, uniform in both geometries. -/
structure PurityMajorant (m : ℕ → ℕ) where
  err : ℕ → ℝ
  nonneg : ∀ D, 0 ≤ err D
  vanish : Tendsto err atTop (𝓝 0)
  bound : ∀ (L D : ℕ) [NeZero L] [Fact (1 < L)] [NeZero D] (t : Domain L),
    t.size ≤ m D → (∫ x, t.P D x ∂law L D) ≤ err D

def Subquadratic.majorant (hm : Subquadratic m) : PurityMajorant m where
  err D := gridError (m D) D
  nonneg _ := mul_nonneg zero_le_two (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
  vanish := hm.vanish
  bound _ _ _ _ _ t hn := t.grid_bound hn

theorem PurityMajorant.replica (hm : PurityMajorant m) (h : ℕ) :
    ReplicaBounds h ↔ ReplicaOutside h (fun _ D _ _ t ↦ t.size ≤ m D) := by
  exact replica_iff_outside h _ _ hm.vanish hm.nonneg hm.bound

theorem PurityMajorant.uniform (hm : PurityMajorant m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
      t.size ≤ m D →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2 := by
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [hm.vanish.eventually (gt_mem_nhds (lt_min hε (pow_pos he 2))),
    eventually_gt_atTop (0 : ℕ)] with D hd hD
  have : NeZero D := ⟨hD.ne'⟩
  intro L _ _ t hn
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  have hp := hr.mono fun _ hx ↦ hx.1
  obtain ⟨hl, hu⟩ := (t.estimate hD.ne').mean hi hp
  have hb := lt_min_iff.mp ((hm.bound L D t hn).trans_lt hd)
  have hs := (Real.sqrt_lt' he).mpr hb.2
  exact ⟨⟨integral_nonneg_of_ae hp, hb.1⟩, lt_of_lt_of_le (by linarith only [hs]) hl, hu⟩

theorem linear_volume (k : ℕ) : Subquadratic (fun D ↦ k * D) := by
  have ht : Tendsto (fun D : ℕ ↦ (k : ℝ) * (D : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using inverse_dimension.const_mul (k : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with D hD
  push_cast
  field_simp

theorem Subquadratic.replica (hm : Subquadratic m) (h : ℕ) :
    ReplicaBounds h ↔ ReplicaOutside h (fun _ D _ _ t ↦ t.size ≤ m D) := by
  exact hm.majorant.replica h

theorem Subquadratic.uniform (hm : Subquadratic m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
      t.size ≤ m D →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2 := by
  exact hm.majorant.uniform hε

end PEPSProofs.AmplitudeFinitePowers
