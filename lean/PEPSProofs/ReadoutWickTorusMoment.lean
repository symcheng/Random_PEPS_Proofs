import PEPSProofs.ReadoutWickSupportBound
import PEPSProofs.ReadoutWickFieldPeeling
import PEPSProofs.ReadoutDeletionWideUniform

/-! The four-copy sharp-activity bound for the native torus Gaussian law. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators ENNReal

namespace PEPSProofs.ReadoutBorn

private theorem wickTorus_predecessor_exponent {L n b k : ℕ} (hL : 0 < L)
    (hk : (2 * k + 4) * L ≤ b * L + 4 * n) : (k : ℝ) ≤ (b : ℝ) / 2 + 2 * (n : ℝ) / L := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hk' : (2 * (k : ℝ) + 4) * L ≤ (b : ℝ) * L + 4 * (n : ℝ) := by exact_mod_cast hk
  have hquot : (b : ℝ) / 2 + 2 * (n : ℝ) / L = ((b : ℝ) * L + 4 * (n : ℝ)) / (2 * L) := by
    field_simp [hL'.ne']
    ring
  rw [hquot, le_div_iff₀ (mul_pos (by norm_num) hL')]
  nlinarith only [hk', hL']

private theorem wickTorus_purity_pow {q : ℝ} {n : ℕ} (hn : 0 < n) :
    purity q ^ (n - 1) ≤ 2 * purity q ^ n := by
  have hq : 1 / 2 ≤ purity q := by unfold purity; nlinarith [sq_nonneg (q - 1 / 2)]
  calc
    _ = 1 * purity q ^ (n - 1) := by rw [one_mul]
    _ ≤ (2 * purity q) * purity q ^ (n - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

private theorem wickTorus_numeric_bound {L n b k : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hk : (2 * k + 4) * L ≤ b * L + 4 * n) {d q : ℝ} (hd : 0 < d) :
    2 * purity q ^ (n - 1) * ((21 * spinCharge d ^ k * spinCharge (d ^ 2) ^ (n - 1 - k)) * d⁻¹ ^ b) ≤
      wideSharpSpinWeight d q L n b ^ 2 := by
  have hK {x : ℝ} (hx : 0 ≤ x) : 1 ≤ spinCharge x := deletion_spinCharge_one_le hx
  have hp : 0 ≤ purity q := by unfold purity; positivity
  have hP : 42 * purity q ^ (n - 1) ≤ 96 * purity q ^ n := by
    linarith [wickTorus_purity_pow (q := q) hn, pow_nonneg hp n]
  have hA : spinCharge d ^ k ≤ spinCharge d ^ ((b : ℝ) / 2 + 2 * (n : ℝ) / L) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hK hd.le) (wickTorus_predecessor_exponent hL hk)
  have hB := pow_le_pow_right₀ (hK (sq_nonneg d)) (show n - 1 - k ≤ n by omega)
  have hAB := mul_le_mul hB hA (pow_nonneg (zero_le_one.trans (hK hd.le)) k)
    (pow_nonneg (zero_le_one.trans (hK (sq_nonneg d))) n)
  rw [wideSharpSpinWeight_sq hd]
  calc
    _ = (42 * purity q ^ (n - 1)) * (spinCharge (d ^ 2) ^ (n - 1 - k) * spinCharge d ^ k) * d⁻¹ ^ b := by ring
    _ ≤ (96 * purity q ^ n) * (spinCharge (d ^ 2) ^ n *
        spinCharge d ^ ((b : ℝ) / 2 + 2 * (n : ℝ) / L)) * d⁻¹ ^ b := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul hP hAB ?_ ?_) (pow_nonneg (inv_nonneg.mpr hd.le) _)
      · exact mul_nonneg (pow_nonneg (zero_le_one.trans (hK (sq_nonneg d))) _) (pow_nonneg (zero_le_one.trans (hK hd.le)) _)
      · positivity
    _ = _ := by ring

/-- The sharp root moment on the native torus, using the actual boundary charge
and the two rooted spin charges. -/
theorem lintegral_torus_deletionSharpActivity_sq_le {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : TorusVertex L L → Option (Fin 2))
    (B S : Finset (TorusVertex L L)) (r : TorusVertex L L) (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (a : Fin 2) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    (∫⁻ x, deletionSharpActivity q h B S r a x ^ (2 : ℕ) ∂gaussianGraphLaw Q D 2) ≤
      ENNReal.ofReal (wideSharpSpinWeight (D : ℝ) q L S.card (supportBoundaryCount Q S) ^ 2) := by
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let Q := torusGraph L L
  obtain ⟨J, dec, k, hJ, hp, hk⟩ := torus_rootedDeletionPeeling S ⟨r, hr⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : 0 < S.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hq' : 0 ≤ purity q := by unfold purity; positivity
  refine (lintegral_deletionSharpActivity_sq_le_peeled hD hJ hq hq₁ h B S r hr a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine LE.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (wickInteriorWeight_sum_le J hp hd) (pow_nonneg (inv_nonneg.mpr hd'.le) _))
    (mul_nonneg (by norm_num) (pow_nonneg hq' _))) ?_
  exact wickTorus_numeric_bound hL hN hk hd'

/-- High-bond branch of true-history locality of binary readout. The constant
depends only on the bond dimension and noise, uniformly in the torus, prefix,
root, and radius. -/
theorem largeBond_torusStepError_uniform (D : ℕ) (hD : 64 ≤ D) {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q ≤ 1 / 2) (hDecay : 48 ≤ (D : ℝ) ^ 2 * decayParameter q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
          torusStepError D q H v R ≤ C * (1 - 2 * q) * Real.exp (-decayParameter q / 8) ^ R := by
  by_cases hh : q = 1 / 2
  · subst q
    refine ⟨1, zero_lt_one, ?_⟩
    intro L _ _ H v R _
    rw [torusStepError_half]
    norm_num
  have hq₀ : 0 < q := by
    refine lt_of_le_of_ne hq ?_
    intro he
    rw [← he] at hDecay
    norm_num [decayParameter, purity] at hDecay
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  refine largeBond_torusStepError_uniform_of_wideSharpMoment d hD hq₀ (lt_of_le_of_ne hq₁ hh) hDecay ?_
  intro L _ _ _ _ H v R _ hist a S
  dsimp only
  intro hv hS _
  exact lintegral_torus_deletionSharpActivity_sq_le (Nat.succ_pos d) hq (by linarith) (history H hist)
    (torusPrefixBall v R) S v hv hS a

end PEPSProofs.ReadoutBorn
