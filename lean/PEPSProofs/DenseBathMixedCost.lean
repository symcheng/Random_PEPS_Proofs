import PEPSProofs.DenseBathMixedHolder
import PEPSProofs.DenseBathGamma

/-! Sixth inverse moments on the common closed legs of a deletion.
Keep a certified number of physical rows from the traced denominator. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.MixedProbe

def inverseSix (d : ℝ) : ℝ :=
  ∏ j ∈ Finset.range 6, (1 - (j + 1 : ℕ) / d)⁻¹

/-- The physical row lower bound `q` applies to the traced base only. -/
def cavity (q : ℕ) (d s : ℝ) : ℝ :=
  inverseSix d ^ (s / 3) * (1 / d + 1) ^ (1 / 2 : ℝ) * inverseSix (q * d) ^ (1 / 6 : ℝ)

private theorem factor_pos {d : ℝ} (hd : 6 < d) {i : ℕ} (hi : i ∈ Finset.range 6) :
    0 < 1 - (i + 1 : ℕ) / d := by
  have h : ((i + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Finset.mem_range.mp hi
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < d)).mpr (h.trans_lt hd))

theorem inverseSix_ge_one {d : ℝ} (hd : 6 < d) : 1 ≤ inverseSix d := by
  have h : 0 < d := by linarith
  exact Finset.one_le_prod₀ fun _ hj ↦
    (one_le_inv₀ (factor_pos hd hj)).mpr (sub_le_self _ (by positivity))

theorem inverseSix_antitone {d e : ℝ} (hd : 6 < d) (he : d ≤ e) : inverseSix e ≤ inverseSix d := by
  have h : 0 < d := by linarith
  unfold inverseSix
  refine Finset.prod_le_prod₀ (fun _ hi ↦ inv_nonneg.mpr (factor_pos (hd.trans_le he) hi).le) ?_
  intro i hi
  exact inv_anti₀ (factor_pos hd hi)
    (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity : 0 ≤ ((i + 1 : ℕ) : ℝ)) h he) 1)

theorem shape_pos {d : ℝ} {q : ℕ} (hq : 2 ≤ q) (hd : 6 < d) : 6 < q * d := by
  have h : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  exact hd.trans_le (le_mul_of_one_le_left (by linarith) h)

theorem cavity_ge_one {q : ℕ} (hq : 2 ≤ q) {d s : ℝ} (hd : 6 < d) (hs : 0 ≤ s) :
    1 ≤ cavity q d s := by
  have hd₀ : 0 < d := by linarith
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (inverseSix_ge_one hd) (by positivity))
      (Real.one_le_rpow (le_add_of_nonneg_left (by positivity)) (by norm_num)))
    (Real.one_le_rpow (inverseSix_ge_one (shape_pos hq hd)) (by norm_num))

theorem cavity_antitone {q : ℕ} (hq : 2 ≤ q) {d e s : ℝ}
    (hd : 6 < d) (he : d ≤ e) (hs : 0 ≤ s) : cavity q e s ≤ cavity q d s := by
  have he₀ : 0 < e := by linarith
  have hd₀ : 0 < d := by linarith
  have h₁ := zero_lt_one.trans_le (inverseSix_ge_one (hd.trans_le he))
  have h₂ := zero_lt_one.trans_le (inverseSix_ge_one (shape_pos hq (hd.trans_le he)))
  have ha := inverseSix_antitone hd he
  have hb := inverseSix_antitone (shape_pos hq hd) (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q))
  have h₃ := zero_lt_one.trans_le (inverseSix_ge_one hd)
  unfold cavity
  gcongr

theorem gamma_six {n : ℕ} (hn : 6 < n) :
    bornGammaMeanMoment n (-6) = ENNReal.ofReal (inverseSix n) := by
  simpa [inverseSix] using denseBath_bornGammaMeanMoment_neg_nat hn

/-- Pay for the target at shape at least d and for the base at shape
at least q*d. The target exponent may vanish if a site is skipped. -/
theorem cost {d n p q : ℕ} (hd : 6 < d) (hn : d ≤ n) (hq : 2 ≤ q) (hp : q ≤ p)
    {s l a : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (ha : 0 ≤ a) (ha' : a ≤ 2 * s * l) :
    bornGammaMeanMoment n (-6) ^ (a / 6) *
      ENNReal.ofReal (1 / (d : ℝ) + 1) ^ (l / 2) *
      bornGammaMeanMoment (p * d) (-6) ^ (l / 6) ≤ ENNReal.ofReal (cavity q d s) ^ l := by
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hdq := shape_pos hq hd'
  have hdq' : 6 < q * d := by exact_mod_cast hdq
  have hpd := Nat.mul_le_mul_right d hp
  have hB := inverseSix_ge_one hd'
  have hP : 0 < 1 / (d : ℝ) + 1 := by positivity
  have hF := inverseSix_ge_one hdq
  have h₁ := inverseSix_antitone hd' (by exact_mod_cast hn : (d : ℝ) ≤ n)
  have h₂ := inverseSix_antitone hdq (by exact_mod_cast hpd : (q : ℝ) * d ≤ ↑(p * d : ℕ))
  rw [gamma_six (hd.trans_le hn), gamma_six (hdq'.trans_le hpd), cavity,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hB) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hP.le (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hF) (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ hl, ENNReal.mul_rpow_of_nonneg _ _ hl,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * l = l / 2 by ring, show (1 / 6 : ℝ) * l = l / 6 by ring]
  refine mul_le_mul' (mul_le_mul' ?_ le_rfl)
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h₂) (by positivity))
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h₁) (by positivity : 0 ≤ a / 6)).trans ?_
  exact ENNReal.rpow_le_rpow_of_exponent_le
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hB) (by linarith)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p q : ℕ}

/-- Actual conditional deletion bound on the common closed register. -/
theorem step_ae (hq : 2 ≤ q) (hqp : q ≤ p) (hD : D ≠ 0)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    (hd : 6 < D ^ S.card) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      ENNReal.ofReal (cavity q (D ^ S.card : ℕ) s) ^ l := by
  classical
  intro l
  have hp : 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hl, hl₂⟩ := denseBath_holder_bounds hs₁
  have hl₀ : 0 ≤ l := hl.le
  let b : ℝ := if v ∈ X then 2 * s * l else 0
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  have hb' : b ≤ 2 * s * l := by unfold b; split <;> [exact le_rfl; positivity]
  have hc : b ≤ 2 * l := hb'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hs₁ hl₀])
  filter_upwards [bornTiltDeletionStep_closed_ae hD (NeZero.ne p) H K y a X U v hv S hS (2 * s * l) l]
    with r ⟨T, B, Z, hT, ht, hB, htB, hZ, hz, he⟩
  rw [he]
  refine (three hd T B Z hT ht hB htB hZ hz _ _
    (bornSiteProfile_unit K a v) (bornSiteProfile_unit H y v) hb hl₀ hc hl₂).trans ?_
  exact cost hd (denseBath_bornClosedSiteShape_le hp _ _) hq hqp hs hl₀ hb hb'

end PEPSProofs.ReadoutBorn.MixedProbe
