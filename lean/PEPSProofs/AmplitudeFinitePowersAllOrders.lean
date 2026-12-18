import PEPSProofs.AmplitudeFinitePowersPathTransfer

/-! The original Gaussian amplitude obstruction at every fixed volume power, in both geometries. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

theorem path_volume {n D h : ℕ} (hd : 0 < D) (hn : 4 * D ^ (2 * h) < n) :
    Real.exp (-48) * Real.exp (-60 * n / (D : ℝ) ^ h) ≤
      Real.exp (-(48 + 60 * (Nat.sqrt (n + 1) : ℝ))) := by
  let s := Nat.sqrt (n + 1)
  have hs : (s : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.sqrt_le' (n + 1)
  have ht : ((D : ℝ) ^ h) ^ 2 + 1 ≤ n := by
    rw [← pow_mul, Nat.mul_comm h]
    exact_mod_cast (show D ^ (2 * h) + 1 ≤ n by omega)
  have hl : (s : ℝ) * D ^ h ≤ n := by
    linarith only [hs, ht, sq_nonneg ((s : ℝ) - (D : ℝ) ^ h)]
  rw [← Real.exp_add, Real.exp_le_exp, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  change -60 * (n : ℝ) ≤ (-(48 + 60 * (s : ℝ)) - -48) * (D : ℝ) ^ h
  linarith only [hl]

theorem exponential_all_orders (h : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] (t : Domain L),
      let b := Real.exp (-48) * Real.exp (-60 * t.size / (D : ℝ) ^ h)
      b ≤ (∫ x, 1 - t.P D x ∂law L D) ∧ b ≤ ∫ x, t.error D x ∂law L D := by
  filter_upwards [(powerMajorant (2 * h)).uniform (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 2] with D he hd
  have hp : 0 < D := by omega
  have : NeZero D := ⟨hp.ne'⟩
  intro L _ _ t b
  obtain ⟨hi, hr⟩ := t.purity (D := D)
  have hb : b ≤ ∫ x, 1 - t.P D x ∂law L D := by
    rcases le_or_gt t.size (4 * D ^ (2 * h)) with hn | hn
    · have hu := (he L t hn).1.2
      rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
      have h₁ : Real.exp (-48) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num)
          (le_trans (by norm_num) (Real.add_one_le_exp 48))
      have h₂ : Real.exp (-60 * t.size / (D : ℝ) ^ h) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (by positivity)) (by positivity))
      exact (mul_le_of_le_one_right (Real.exp_pos _).le h₂).trans (h₁.trans (by linarith))
    obtain ⟨m, l, hm, hl, hpath⟩ := t.path_product hd
    exact (path_volume hp hn).trans (path_lower hm hl hpath)
  refine ⟨hb, hb.trans ?_⟩
  have ht := t.estimate hp.ne'
  refine integral_mono_ae ((integrable_const _).sub hi) ht.integrable ?_
  filter_upwards [hr, ht.lower] with x hx hg
  nlinarith [Real.sq_sqrt hx.1, sq_nonneg (1 - Real.sqrt (t.P D x))]

/-- Theorem amp:thm:finitepowers (main.tex, lines 2046–2067).
For the exponential bound the witnesses are exp(-48) and 60. Only the
threshold needs to depend on the order. This also includes order zero. -/
theorem finite_powers (h : ℕ) :
    (∃ (D₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ D : ℕ, D₀ ≤ D →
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
  obtain ⟨D₀, hD⟩ := eventually_atTop.1 (exponential_all_orders h)
  exact ⟨⟨D₀, Real.exp (-48), 60, Real.exp_pos _, by norm_num, hD⟩, finite_powers_limits h⟩

end PEPSProofs.AmplitudeFinitePowers
