import PEPSProofs.AmplitudeFinitePowersTest

/-! Uniform fixed-moment inequalities for the actual singleton-normalized patch coefficients. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

theorem tangent_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (k + 1 : ℝ) * (y ^ k * x) ≤ x ^ (k + 1) + k * y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
      rcases le_total x y with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
    rw [Nat.cast_succ]
    linear_combination h + y * ih

theorem even_tangent (x y : ℝ) (k : ℕ) (hk : Even (k + 1)) :
    (k + 1 : ℝ) * (y ^ k * x) ≤ x ^ (k + 1) + k * y ^ (k + 1) := by
  have h := tangent_nonneg |x| |y| (abs_nonneg _) (abs_nonneg _) k
  rw [hk.pow_abs, hk.pow_abs, ← abs_pow, ← abs_mul] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans h

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

theorem normalized_le_raw (A : Finset V) (k : ℕ) (hk : Even k) :
    (∫ x, randomCoeff A x ^ k ∂gaussianGraphLaw G D 1) ≤
      ∫ x, rawCoeff A x ^ k ∂gaussianGraphLaw G D 1 := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨hm, hn, he⟩ := mixed_moment (G := G) (D := D) A k
    have hr := (raw_moment (G := G) (D := D) A (k + 1)).1
    have h := integral_mono (hm.const_mul (k + 1 : ℝ)) (hr.add (hn.const_mul (k : ℝ)))
      (fun x ↦ even_tangent _ _ k hk)
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, he, integral_add hr (hn.const_mul _), integral_const_mul] at h
    linarith only [h]

theorem randomCoeff_integrable_pow (A : Finset V) (k : ℕ) :
    Integrable (fun x ↦ randomCoeff A x ^ k) (gaussianGraphLaw G D 1) := by
  cases k with
  | zero => simpa only [pow_zero] using (integrable_const (μ := gaussianGraphLaw G D 1) (1 : ℝ))
  | succ k => exact (mixed_moment A k).2.1

theorem randomCoeff_even_moment (A : Finset V) (k : ℕ) (hk : Even k) :
    (∫ x, |randomCoeff A x| ^ k ∂gaussianGraphLaw G D 1) ≤
      (k.factorial : ℝ) ^ A.card * ((D : ℝ)⁻¹ ^ (k / 2)) ^ supportBoundaryCount G A := by
  simp_rw [hk.pow_abs]
  exact (normalized_le_raw A k hk).trans (raw_moment A k).2

open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem torus_even_moment (A : Finset (TorusVertex L L)) (k : ℕ) (hk : Even k) :
    (∫ x, |randomCoeff A x| ^ k ∂gaussianGraphLaw (torusGraph L L) D 1) ≤
      (k.factorial : ℝ) ^ A.card * ((D : ℝ)⁻¹ ^ halfPerimeter A) ^ k := by
  refine (randomCoeff_even_moment A k hk).trans_eq ?_
  rw [← twice_halfPerimeter, pow_mul, ← pow_mul _ (k / 2), Nat.div_mul_cancel hk.two_dvd,
    ← pow_mul, ← pow_mul, Nat.mul_comm k]

theorem randomCoeff_eLpNorm (A : Finset V) (k : ℕ) (hk : k ≠ 0) :
    eLpNorm (randomCoeff A) k (gaussianGraphLaw G D 1) =
      ENNReal.ofReal ((∫ x, |randomCoeff A x| ^ k ∂gaussianGraphLaw G D 1) ^ (k : ℝ)⁻¹) := by
  have hi : Integrable (randomCoeff A) (gaussianGraphLaw G D 1) := by
    simpa only [pow_one] using randomCoeff_integrable_pow (G := G) (D := D) A 1
  have he := ofReal_integral_norm_eq_lintegral_enorm (randomCoeff_integrable_pow (G := G) (D := D) A k)
  simp only [enorm_pow, norm_pow, Real.norm_eq_abs] at he
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hk) (by simp)
    hi.aestronglyMeasurable, ENNReal.toReal_natCast, one_div,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ pow_nonneg (abs_nonneg _) _) (by positivity)]
  simp only [ENNReal.rpow_natCast, he]

theorem torus_Lp (A : Finset (TorusVertex L L)) (k : ℕ) (hk : k ≠ 0) (hev : Even k)
    {p : ℝ≥0∞} (hp : p ≤ k) :
    eLpNorm (randomCoeff A) p (gaussianGraphLaw (torusGraph L L) D 1) ≤
      ENNReal.ofReal (((k.factorial : ℝ) ^ A.card) ^ (k : ℝ)⁻¹ *
        (D : ℝ)⁻¹ ^ halfPerimeter A) := by
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
  rw [randomCoeff_eLpNorm A k hk]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ ↦ by positivity))
    (torus_even_moment A k hev) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hk]

/-- The per-site constant depends only on the exponent. No bound on the side
length or support size is used. -/
theorem torus_finite_Lp (p : ℝ≥0∞) (hp : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L D : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero D]
      (A : Finset (TorusVertex L L)),
      eLpNorm (randomCoeff A) p (gaussianGraphLaw (torusGraph L L) D 1) ≤
        ENNReal.ofReal (C ^ A.card * (D : ℝ)⁻¹ ^ halfPerimeter A) := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hp
  let k := 2 * (n + 1)
  have hk : k ≠ 0 := by unfold k; omega
  have hev : Even k := even_two_mul _
  have hpk : p ≤ k := hn.le.trans (by exact_mod_cast (show n ≤ k by unfold k; omega))
  refine ⟨(k.factorial : ℝ) ^ (k : ℝ)⁻¹, by positivity, ?_⟩
  intro L D _ _ _ _ A
  simpa only [← Real.rpow_natCast_mul (Nat.cast_nonneg k.factorial),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg k.factorial), mul_comm (A.card : ℝ)] using
    torus_Lp (D := D) A k hk hev hpk

end PEPSProofs.AmplitudeFinitePowers
