import PEPSProofs.DenseBathRowMoments
import PEPSProofs.DenseBathMixedHolder
import PEPSProofs.ReadoutDeletionCharge

/-! Interpolate the two row-pair endpoints and apply them to a single
deletion under the true history. The price is uniform in the exponent. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.RowPair

theorem split_powers {x z a l : ℝ} (hx : 0 < x) (hz : 0 < z)
    (ha : 0 ≤ a) (hc : a ≤ 2 * l) :
    ENNReal.ofReal (x ^ (-a) * z ^ l) =
      ENNReal.ofReal ((x ^ 4)⁻¹ * z ^ 2) ^ (a / 4) *
        ENNReal.ofReal (z ^ 2) ^ (l / 2 - a / 4) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), mul_assoc, ← Real.rpow_add (by positivity),
    add_sub_cancel, ← Real.rpow_two, ← Real.rpow_mul hz.le, show 2 * (l / 2) = l by ring,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hx.le,
    show (↑(4 : ℕ) : ℝ) * (a / 4) = a by push_cast; ring, Real.rpow_neg hx.le]

theorem joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X R : Ω → ℝ) (mx : Measurable X) (mr : Measurable R)
    (hx : ∀ᵐ x ∂μ, 0 < X x) (hr : ∀ᵐ x ∂μ, 0 < R x)
    {a l : ℝ} (ha : 0 ≤ a) (hc : a ≤ 2 * l) (hl : l ≤ 2) {A : ℝ≥0∞}
    (h₁ : (∫⁻ x, ENNReal.ofReal ((X x ^ 4)⁻¹ * R x ^ 2) ∂μ) ≤ A)
    (h₀ : (∫⁻ x, ENNReal.ofReal (R x ^ 2) ∂μ) ≤ A) :
    (∫⁻ x, ENNReal.ofReal (X x ^ (-a) * R x ^ l) ∂μ) ≤ A ^ (l / 2) := by
  have h₄ : 0 ≤ a / 4 := by positivity
  have hb : 0 ≤ l / 2 - a / 4 := by linarith
  have hi := MixedProbe.interpolate μ (fun x ↦ ENNReal.ofReal ((X x ^ 4)⁻¹ * R x ^ 2))
    (fun x ↦ ENNReal.ofReal (R x ^ 2)) (fun _ ↦ 1) (by fun_prop) (by fun_prop)
    measurable_const h₄ hb (le_refl (0 : ℝ)) (by linarith)
  simp only [ENNReal.rpow_zero, mul_one] at hi
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hi.trans ?_)
  · filter_upwards [hx, hr] with x hX hR
    exact split_powers hX hR ha hc
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h₁ h₄) (ENNReal.rpow_le_rpow h₀ hb)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ h₄ hb, add_sub_cancel]

def price (p : ℕ) (d : ℝ) :=
  (1 / d + 1) * (inverseFourth d * (1 - 1 / d)⁻¹ * (1 - 1 / d)⁻¹) *
    (1 + 8 / ((p : ℝ) * (d - 5)))

def cavity (p : ℕ) (d : ℝ) := Real.sqrt (price p d)

theorem one_le_factor {d : ℝ} (hd : 5 < d) : 1 ≤ (1 - 1 / d)⁻¹ := by
  have h : 0 < d := by linarith
  exact (one_le_inv₀ (sub_pos.mpr ((div_lt_one h).mpr (by linarith)))).mpr
    (sub_le_self 1 (by positivity))

theorem price_ge_one {d : ℝ} (hd : 5 < d) (p : ℕ) : 1 ≤ price p d := by
  have h₁ := one_le_factor hd
  have h₄ := inverseFourth_one_le (by linarith : 4 < d)
  have hd₀ : 0 < d := by linarith
  have h₅ : 0 < d - 5 := by linarith
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [show 0 ≤ 1 / d by positivity] : 1 ≤ 1 / d + 1)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₄ h₁) h₁))
    (le_add_of_nonneg_right (by positivity))

theorem price_anti {q p : ℕ} (hq : 0 < q) (hp : q ≤ p) {d e : ℝ}
    (hd : 5 < d) (he : d ≤ e) : price p e ≤ price q d := by
  have hd₀ : 0 < d := by linarith
  have he₀ : 0 < e := by linarith
  have h₅ : 0 < d - 5 := by linarith
  have he₅ : 0 < e - 5 := by linarith
  have hd₁ : 0 < 1 - 1 / d := sub_pos.mpr ((div_lt_one hd₀).mpr (by linarith))
  have he₁ : 0 < 1 - 1 / e := sub_pos.mpr ((div_lt_one he₀).mpr (by linarith))
  have hd₄ := zero_lt_one.trans_le (inverseFourth_one_le (by linarith : 4 < d))
  have he₄ := zero_lt_one.trans_le (inverseFourth_one_le (by linarith : 4 < e))
  have h₄ := inverseFourth_weakly_decreasing (by linarith : 4 < d) he
  have h₁ := (inv_le_inv₀ he₁ hd₁).mpr
    (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hd₀ he) 1)
  unfold price
  gcongr

theorem cost_price {d : ℕ} (hd : 5 < d) (p : ℕ) :
    cost d p = ENNReal.ofReal (price p d) := by
  have hd' : (5 : ℝ) < d := by exact_mod_cast hd
  have h₁ := zero_lt_one.trans_le (one_le_factor hd')
  have h₄ := zero_lt_one.trans_le (inverseFourth_one_le (by linarith : (4 : ℝ) < d))
  have he₄ : moment d 4 = ENNReal.ofReal (inverseFourth d) := by
    rw [moment, denseBath_bornGammaMeanMoment_neg_nat (by omega : 4 < d)]
    norm_num [Finset.prod_range_succ, inverseFourth]
    congr 1
    ac_rfl
  have he₁ : moment d 1 = ENNReal.ofReal (1 - 1 / (d : ℝ))⁻¹ := by
    rw [moment, denseBath_bornGammaMeanMoment_neg_nat (by omega : 1 < d)]
    simp
  rw [cost, base, he₄, he₁, price,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h₄.le]

theorem cost_le_cavity {d p q : ℕ} (hd : 5 < d) (hq : 0 < q) (hp : q ≤ p)
    {l : ℝ} (hl : 0 ≤ l) :
    cost d p ^ (l / 2) ≤ ENNReal.ofReal (cavity q d) ^ l := by
  have hd' : (5 : ℝ) < d := by exact_mod_cast hd
  have hn := zero_le_one.trans (price_ge_one hd' q)
  rw [cost_price hd, cavity, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hn (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * l = l / 2 by ring]
  exact ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (price_anti hq hp hd' le_rfl)) (by positivity)

variable {I V : Type*} [Fintype I] [DecidableEq I] [LinearOrder V] {d p q : ℕ}

/-- Uniform bound including the case where the target exponent is zero. -/
theorem joint_closed (hp : 1 < p) (hd : 5 < d) (hq : 0 < q) (hqp : q ≤ p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (v : V)
    {B T Z : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (hT : T.PosSemidef) (ht : T.trace = 1) (hZ : Z.PosSemidef) (hz : Z.trace = 1)
    {b l : ℝ} (h₀ : 0 ≤ b) (hc : b ≤ 2 * l) (hl : l ≤ 2) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe T (bornSiteProfile K a v) x ^ (-b) *
      (bornClosedSiteProbe B (bornSiteProfile H y v) x / bornClosedSiteProbe Z none x) ^ l)
        ∂law (Fin p × (Fin d × I))) ≤ ENNReal.ofReal (cavity q d) ^ l := by
  have : NeZero p := ⟨by omega⟩
  have hd₀ : 0 < d := by omega
  have mB := bornClosedSiteProbe_measurable (d := d) B _ (bornSiteProfile_unit H y v)
  have mT := bornClosedSiteProbe_measurable (d := d) T _ (bornSiteProfile_unit K a v)
  have mZ := bornClosedSiteProbe_measurable (d := d) (p := p) Z none (by simp)
  have eB := bornClosedSiteProbe_ae_pos hd₀ B hB hb _ (bornSiteProfile_unit H y v)
  have eT := bornClosedSiteProbe_ae_pos hd₀ T hT ht _ (bornSiteProfile_unit K a v)
  have eZ := bornClosedSiteProbe_ae_pos (p := p) hd₀ Z hZ hz none (by simp)
  refine (joint _ _ _ mT (mB.div mZ) eT ?_ h₀ hc hl
    (closed_endpoint hp hd H K y a v hB hb hT ht hZ hz)
    (skipped hp hd hB hb hZ hz _ (bornSiteProfile_unit H y v))).trans
      (cost_le_cavity hd hq hqp (by linarith))
  filter_upwards [eB, eZ] with x h₁ h₂
  exact div_pos h₁ h₂

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Cyclic-pair conditional deletion bound on the common closed register. -/
theorem step_ae (hq : 2 ≤ q) (hqp : q ≤ p) (hD : D ≠ 0)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    (hd : 5 < D ^ S.card) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      ENNReal.ofReal (cavity q (D ^ S.card : ℕ)) ^ l := by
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
  exact joint_closed hp hd (by omega) hqp H K y a v hB htB hT ht hZ hz hb hc hl₂

theorem cavity_ge_one {d : ℝ} (hd : 5 < d) (q : ℕ) : 1 ≤ cavity q d := by
  simpa only [cavity, Real.sqrt_one] using Real.sqrt_le_sqrt (price_ge_one hd q)

theorem cavity_antitone (hq : 0 < q) {d e : ℝ} (hd : 5 < d) (he : d ≤ e) :
    cavity q e ≤ cavity q d :=
  Real.sqrt_le_sqrt (price_anti hq le_rfl hd he)

end PEPSProofs.ReadoutBorn.RowPair
