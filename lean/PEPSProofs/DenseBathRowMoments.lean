import PEPSProofs.DenseBathRowPair
import PEPSProofs.DenseBathMixedProbe
import PEPSProofs.DenseBathGamma

/-! The cyclic-pair estimate on the original Gaussian array. Within a
physical row the numerator and the inverse probe use the same sample.
The two matrices can be unrelated, or identical. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.RowPair

variable {I : Type*} [Fintype I] [DecidableEq I] {d p : ℕ}

def weight (B : Matrix I I ℂ) (x : Sample (Fin d × I)) :=
  ENNReal.ofReal (gaussianProbeTrace B x ^ 2)

def inverse (T : Matrix I I ℂ) (x : Sample (Fin d × I)) :=
  ENNReal.ofReal ((gaussianProbeTrace T x)⁻¹)

/-- At any integer order below the row count, one bound works both with
and without the prefix weight. No independence inside the row is needed. -/
theorem probe_bound {B T : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (hT : T.PosSemidef) (ht : T.trace = 1) {m : ℕ} (hm : m < d) :
    Bound (weight (d := d) B) (ENNReal.ofReal (1 / (d : ℝ) + 1))
      (fun x ↦ inverse T x ^ m) (bornGammaMeanMoment d (-(m : ℝ))) := by
  have hd : 0 < d := Nat.zero_le m |>.trans_lt hm
  have hpow : 0 < (d : ℝ) + -(m : ℝ) := by
    rw [← sub_eq_add_neg]
    exact sub_pos.mpr (by exact_mod_cast hm)
  have hraw : (∫⁻ x, inverse T x ^ m ∂law (Fin d × I)) ≤
      bornGammaMeanMoment d (-(m : ℝ)) := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (gaussianProbeTrace_rpow_lintegral_le_gamma hd T hT ht
        (Or.inl (neg_nonpos.mpr (Nat.cast_nonneg m))) hpow)
    filter_upwards [gaussianProbeTrace_ae_pos_of_pos hd T hT ht] with x hx
    unfold inverse
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr hx.le)]
  refine ⟨by unfold inverse; fun_prop, hraw, ?_⟩
  exact (MixedProbe.mixed_nat hd hB hb hT ht m).trans (mul_le_mul' le_rfl hraw)

def moment (d m : ℕ) := bornGammaMeanMoment d (-(m : ℝ))

def base (d : ℕ) :=
  ENNReal.ofReal (1 / (d : ℝ) + 1) * (moment d 4 * moment d 1 * moment d 1)

/-- If the distinguished row is one end of a pair, one inverse power is
moved from a first moment to a fourth moment. The ratio is (d-1)/(d-5). -/
theorem collision (hd : 5 < d) :
    ENNReal.ofReal (1 / (d : ℝ) + 1) * (moment d 1 * moment d 5) =
      base d + base d * ENNReal.ofReal (4 / ((d : ℝ) - 5)) := by
  have hd' : 5 < (d : ℝ) := by exact_mod_cast hd
  have h₁ : 0 < 1 - 1 / (d : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have h₅ : 0 < 1 - 5 / (d : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hd')
  have hx : moment d 1 = ENNReal.ofReal (1 - 1 / (d : ℝ))⁻¹ := by
    rw [moment, denseBath_bornGammaMeanMoment_neg_nat (by omega : 1 < d)]
    simp
  have hy : moment d 5 = moment d 4 * ENNReal.ofReal (1 - 5 / (d : ℝ))⁻¹ := by
    unfold moment
    rw [denseBath_bornGammaMeanMoment_neg_nat hd,
      denseBath_bornGammaMeanMoment_neg_nat (by omega : 4 < d), Finset.prod_range_succ,
      mul_comm, ENNReal.ofReal_mul (by norm_num; linarith), mul_comm]
    norm_num
  have hz : ENNReal.ofReal (1 - 5 / (d : ℝ))⁻¹ =
      moment d 1 * (1 + ENNReal.ofReal (4 / ((d : ℝ) - 5))) := by
    have he : (1 - 5 / (d : ℝ))⁻¹ = (1 - 1 / (d : ℝ))⁻¹ * (1 + 4 / ((d : ℝ) - 5)) := by
      have h₀ : (0 : ℝ) < d := by linarith
      have h : 0 < (d : ℝ) - 5 := by linarith
      have h' : 0 < (d : ℝ) - 1 := by linarith
      field_simp
      ring
    rw [he, hx, ENNReal.ofReal_mul (inv_pos.mpr h₁).le,
      ENNReal.ofReal_add zero_le_one (div_nonneg (by norm_num) (by linarith)), ENNReal.ofReal_one]
  rw [hy, hz, ← mul_one_add]
  unfold base
  ac_rfl

def cost (d p : ℕ) :=
  base d * ENNReal.ofReal (1 + 8 / ((p : ℝ) * ((d : ℝ) - 5)))

theorem cost_eq (hd : 5 < d) (p : ℕ) :
    base d + ENNReal.ofReal (2 / (p : ℝ)) *
      (base d * ENNReal.ofReal (4 / ((d : ℝ) - 5))) = cost d p := by
  have hd' : 0 < (d : ℝ) - 5 := by exact sub_pos.mpr (by exact_mod_cast hd)
  rw [mul_left_comm, ← mul_one_add, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (p : ℝ)),
    div_mul_div_comm, show (2 : ℝ) * 4 = 8 by norm_num, cost,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]

/-- The actual Gaussian fourth inverse moment with a traced denominator
and an arbitrary prefix row. The bound holds also when j = r. -/
theorem gaussian_rows (hp : 1 < p) (hd : 5 < d) (j r : Fin p)
    {B T Z : Matrix I I ℂ}
    (hB : B.PosSemidef) (hb : B.trace = 1)
    (hT : T.PosSemidef) (ht : T.trace = 1) (hZ : Z.PosSemidef) (hz : Z.trace = 1) :
    (∫⁻ x, weight B (closedRowBlock j x) * inverse T (closedRowBlock r x) ^ 4 *
      ENNReal.ofReal ((mean (fun i y ↦ gaussianProbeTrace Z (closedRowBlock i y)) x ^ 2)⁻¹)
        ∂law (Fin p × (Fin d × I))) ≤ cost d p := by
  have hd₀ : 0 < d := by omega
  have h₀ : (∫⁻ z, weight B z ∂law (Fin d × I)) ≤ ENNReal.ofReal (1 / (d : ℝ) + 1) := by
    simpa [weight] using MixedProbe.mixed_nat hd₀ hB hb hB hb 0
  rw [← cost_eq hd]
  refine endpoint_rows hp j r (by unfold weight; fun_prop) h₀ (gaussianProbeTrace Z)
    (by fun_prop) (gaussianProbeTrace_ae_pos_of_pos hd₀ Z hZ hz) (by unfold inverse; fun_prop)
    (D₁ := moment d 1) (D₄ := moment d 4) (D₅ := moment d 5) ?_ ?_ ?_ ?_ (collision hd).le
  · simpa only [pow_one, inverse, moment] using probe_bound hB hb hZ hz (by omega : 1 < d)
  · exact probe_bound hB hb hT ht (by omega : 4 < d)
  · exact probe_bound hB hb hT ht hd
  · exact probe_bound hB hb hZ hz hd

omit [DecidableEq I] in
theorem traced_probe (Z : Matrix I I ℂ) (x : Sample (Fin p × (Fin d × I))) :
    bornClosedSiteProbe Z none x =
      mean (fun i y ↦ gaussianProbeTrace Z (closedRowBlock i y)) x := by
  rw [bornClosedSiteProbe, gaussianProbeTrace_closedDensity, closedTracedProbe_eq_closedWeightedProbe]
  rfl

omit [DecidableEq I] in
theorem selected_probe (T : Matrix I I ℂ) (r : Fin p) (x : Sample (Fin p × (Fin d × I))) :
    bornClosedSiteProbe T (some (bornBasisVector r)) x =
      gaussianProbeTrace T (closedRowBlock r x) := by
  simp only [bornClosedSiteProbe, gaussianProbeTrace_closedDensity,
    closedTracedProbe_eq_closedWeightedProbe, closedWeightedProbe, Fintype.sum_unique,
    Nat.cast_one, inv_one, one_mul]
  unfold gaussianProbeTrace
  suffices gaussianProbeMatrix (closedRowBlock (default : Fin 1)
      (gaussianCollapsePhysical (bornBasisVector r) x)) = gaussianProbeMatrix (closedRowBlock r x) by
    rw [this]
  ext a b
  simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_closedRowBlock,
    coordinate_gaussianCollapsePhysical, bornBasisVector, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {V : Type*} [LinearOrder V]

/-- Averaging a traced register preserves any uniform single-row bound.
Here the remaining factors in W need not be independent of the row. -/
theorem profile_le (hp : 0 < p) (hd : 0 < d)
    (H : Finset V) (y : H → Fin p) (v : V)
    {T : Matrix I I ℂ} (hT : T.PosSemidef) (ht : T.trace = 1)
    (W : Sample (Fin p × (Fin d × I)) → ℝ≥0∞) (hW : Measurable W)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ConvexOn ℝ (Set.Ioi 0) f)
    (hn : ∀ t, 0 < t → 0 ≤ f t) {K : ℝ≥0∞}
    (h : ∀ i, (∫⁻ x, W x * ENNReal.ofReal (f (gaussianProbeTrace T (closedRowBlock i x)))
      ∂law (Fin p × (Fin d × I))) ≤ K) :
    (∫⁻ x, W x * ENNReal.ofReal (f (bornClosedSiteProbe T (bornSiteProfile H y v) x))
      ∂law (Fin p × (Fin d × I))) ≤ K := by
  by_cases hv : v ∈ H
  · simpa only [bornSiteProfile, dite_eq_left hv, selected_probe] using h (y ⟨v, hv⟩)
  have hm (i : Fin p) := closedRowBlock_measurePreserving (I := I) (d := d) i
  simp only [bornSiteProfile, dite_eq_right hv, traced_probe]
  exact mean_le hp _ (fun i ↦ (measurable_gaussianProbeTrace T).comp (hm i).measurable)
    (ae_all_iff.mpr fun i ↦ (hm i).quasiMeasurePreserving.ae
      (gaussianProbeTrace_ae_pos_of_pos hd T hT ht)) W hW hf hc hn h

theorem fourth_profile (hp : 1 < p) (hd : 5 < d) (j : Fin p)
    (K : Finset V) (a : K → Fin p) (v : V)
    {B T Z : Matrix I I ℂ}
    (hB : B.PosSemidef) (hb : B.trace = 1)
    (hT : T.PosSemidef) (ht : T.trace = 1) (hZ : Z.PosSemidef) (hz : Z.trace = 1) :
    (∫⁻ x, weight B (closedRowBlock j x) * ENNReal.ofReal ((bornClosedSiteProbe Z none x ^ 2)⁻¹) *
      ENNReal.ofReal ((bornClosedSiteProbe T (bornSiteProfile K a v) x ^ 4)⁻¹)
        ∂law (Fin p × (Fin d × I))) ≤ cost d p := by
  have hd₀ : 0 < d := by omega
  have hz₀ : Measurable (bornClosedSiteProbe (p := p) (d := d) Z none) :=
    measurable_gaussianProbeTrace _
  have hj := closedRowBlock_measurePreserving (I := I) (d := d) j
  have hc : ConvexOn ℝ (Set.Ioi 0) (fun z : ℝ ↦ (z ^ 4)⁻¹) := by
    simpa using (convexOn_zpow (𝕜 := ℝ) (-4))
  refine profile_le (by omega) hd₀ K a v hT ht
    (fun x ↦ weight B (closedRowBlock j x) * ENNReal.ofReal ((bornClosedSiteProbe Z none x ^ 2)⁻¹))
    (by have := hj.measurable; unfold weight; fun_prop)
    (by fun_prop) hc (fun t ht ↦ by positivity) ?_
  intro r
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (gaussian_rows hp hd j r hB hb hT ht hZ hz)
  filter_upwards [(closedRowBlock_measurePreserving r).quasiMeasurePreserving.ae
    (gaussianProbeTrace_ae_pos_of_pos hd₀ T hT ht)] with x hx
  rw [traced_probe, ← inv_pow _ 4, ENNReal.ofReal_pow (inv_nonneg.mpr hx.le), mul_right_comm]
  rfl

/-- Both transcript profiles refer to the same fresh sample, with no
restriction on the overlap of their selected rows. -/
theorem closed_endpoint (hp : 1 < p) (hd : 5 < d)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (v : V)
    {B T Z : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (hT : T.PosSemidef) (ht : T.trace = 1) (hZ : Z.PosSemidef) (hz : Z.trace = 1) :
    (∫⁻ x, ENNReal.ofReal ((bornClosedSiteProbe T (bornSiteProfile K a v) x ^ 4)⁻¹ *
      (bornClosedSiteProbe B (bornSiteProfile H y v) x / bornClosedSiteProbe Z none x) ^ 2)
      ∂law (Fin p × (Fin d × I))) ≤ cost d p := by
  have : NeZero p := ⟨by omega⟩
  have htm := bornClosedSiteProbe_measurable (d := d) T _ (bornSiteProfile_unit K a v)
  have hzm := bornClosedSiteProbe_measurable (p := p) (d := d) Z none (by simp)
  have hc : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t ^ 2) := by
    simpa using (convexOn_zpow (𝕜 := ℝ) 2)
  let W (x : Sample (Fin p × (Fin d × I))) :=
    ENNReal.ofReal ((bornClosedSiteProbe Z none x ^ 2)⁻¹) *
      ENNReal.ofReal ((bornClosedSiteProbe T (bornSiteProfile K a v) x ^ 4)⁻¹)
  refine le_trans (le_of_eq (lintegral_congr ?_)) (profile_le (by omega) (by omega)
    H y v hB hb W (by unfold W; fun_prop) (by fun_prop) hc (fun t _ ↦ sq_nonneg t) ?_)
  · intro x
    unfold W
    rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (sq_nonneg _)]
    ac_rfl
  · intro j
    refine le_trans (le_of_eq (lintegral_congr ?_))
      (fourth_profile hp hd j K a v hB hb hT ht hZ hz)
    intro x
    unfold W weight
    ac_rfl

theorem double_moment (hp : 1 < p) (hd : 5 < d) :
    moment (p * d) 2 ≤ moment d 1 * moment d 1 := by
  have hpd : 2 * d ≤ p * d := Nat.mul_le_mul_right d hp
  have h₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₁ : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have h₂ : (2 : ℝ) * d ≤ (p * d : ℕ) := by exact_mod_cast hpd
  have h₃ : (0 : ℝ) < (p * d : ℕ) := by linarith
  have h (k : ℝ) (hk : k ≤ 2) : 1 - 1 / (d : ℝ) ≤ 1 - k / (p * d : ℕ) := by
    refine sub_le_sub_left ((div_le_div_iff₀ h₃ h₀).mpr ?_) _
    nlinarith
  have h₄ : 0 < 1 - 1 / (d : ℝ) := sub_pos.mpr ((div_lt_one h₀).mpr h₁)
  have hi (k : ℝ) (hk : k ≤ 2) := (inv_le_inv₀ (h₄.trans_le (h k hk)) h₄).mpr (h k hk)
  unfold moment
  rw [denseBath_bornGammaMeanMoment_neg_nat (by omega : 2 < p * d),
    denseBath_bornGammaMeanMoment_neg_nat (by omega : 1 < d)]
  norm_num only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_one,
    show (0 + 1 : ℕ) = 1 by rfl, show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr h₄).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hi 1 (by norm_num)) (hi 2 le_rfl)
    (inv_pos.mpr (h₄.trans_le (h 2 le_rfl))).le (inv_pos.mpr h₄).le)

theorem skipped (hp : 1 < p) (hd : 5 < d)
    {B Z : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (hZ : Z.PosSemidef) (hz : Z.trace = 1)
    (φ : Option (Fin p → ℂ)) (hφ : ∀ u, φ = some u → ∑ i, Complex.normSq (u i) = 1) :
    (∫⁻ x, ENNReal.ofReal ((bornClosedSiteProbe B φ x / bornClosedSiteProbe Z none x) ^ 2)
      ∂law (Fin p × (Fin d × I))) ≤ cost d p := by
  have : NeZero p := ⟨by omega⟩
  have hpd : 2 * d ≤ p * d := Nat.mul_le_mul_right d hp
  have hm : 1 ≤ moment d 4 := by
    rw [moment, denseBath_bornGammaMeanMoment_neg_nat (by omega : 4 < d), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Finset.one_le_prod₀ fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    have hI : (↑(i + 1 : ℕ) : ℝ) < d := by exact_mod_cast (by omega : i + 1 < d)
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact (one_le_inv₀ (sub_pos.mpr ((div_lt_one hd').mpr hI))).mpr (sub_le_self _ (by positivity))
  have hx := MixedProbe.closed (p := p) (d := d) (by omega) hB hb hZ hz φ none hφ
    (by simp) 1 (by simp only [bornClosedSiteShape]; omega)
  have he (x : Sample (Fin p × (Fin d × I))) :
      bornClosedSiteProbe Z none x ^ (-((2 * 1 : ℕ) : ℝ)) = (bornClosedSiteProbe Z none x ^ 2)⁻¹ := by
    norm_num
  simp only [he, bornClosedSiteShape, mul_one] at hx
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← cost_eq hd]
  refine hx.trans ((mul_le_mul' le_rfl ((double_moment hp hd).trans ?_)).trans le_self_add)
  simpa only [one_mul] using mul_le_mul' (mul_le_mul' hm (le_refl (moment d 1))) (le_refl (moment d 1))

end PEPSProofs.ReadoutBorn.RowPair
