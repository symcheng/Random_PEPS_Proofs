import PEPSProofs.BornClosedProbeMoments
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Independence.Integration

/-! Averaging physical rows without charging both inverse powers to one
row. All comparisons allow a common nonnegative weight on the sample. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.RowPair

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {μ : Measure Ω}

def mean (Z : Fin p → Ω → ℝ) (x : Ω) := ∑ i, (p : ℝ)⁻¹ * Z i x

/-- The other factors of a joint moment are kept in the measure, so
averaging a row does not require it to be independent of those factors. -/
theorem mean_le (hp : 0 < p) (Z : Fin p → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hz : ∀ᵐ x ∂μ, ∀ i, 0 < Z i x)
    (W : Ω → ℝ≥0∞) (hW : Measurable W) {f : ℝ → ℝ} (hf : Measurable f)
    (hc : ConvexOn ℝ (Set.Ioi 0) f) (hn : ∀ x, 0 < x → 0 ≤ f x)
    {K : ℝ≥0∞} (h : ∀ i, (∫⁻ x, W x * ENNReal.ofReal (f (Z i x)) ∂μ) ≤ K) :
    (∫⁻ x, W x * ENNReal.ofReal (f (mean Z x)) ∂μ) ≤ K := by
  have hm : Measurable (mean Z) := by unfold mean; fun_prop
  have hs : ∑ _ : Fin p, (p : ℝ)⁻¹ = 1 := by simp [hp.ne']
  refine le_trans (le_of_eq (lintegral_withDensity_eq_lintegral_mul μ hW
    (hf.comp hm).ennreal_ofReal).symm) ?_
  refine convex_lintegral_mixture_le (μ.withDensity W) _ (fun _ ↦ by positivity) hs Z hZ
    (withDensity_absolutelyContinuous μ W |>.ae_le hz) hf hc hn ?_
  intro i
  exact (lintegral_withDensity_eq_lintegral_mul μ hW (hf.comp (hZ i)).ennreal_ofReal).trans_le (h i)

/-- The inverse square of a mean is bounded by the mean over the
edges of any permutation. -/
private theorem reciprocal {Z : Fin p → ℝ} (hz : ∀ i, 0 < Z i) (hp : 0 < p)
    (e : Equiv.Perm (Fin p)) :
    ((∑ i, (p : ℝ)⁻¹ * Z i) ^ 2)⁻¹ ≤
      ∑ i, (p : ℝ)⁻¹ * ((Z i)⁻¹ * (Z (e i))⁻¹) := by
  let R (i : Fin p) := (Z i + Z (e i)) / 2
  have he : ∑ i, (p : ℝ)⁻¹ * Z i = ∑ i, (p : ℝ)⁻¹ * R i := by
    simp only [R, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp e Z]
    ring
  have hc : ConvexOn ℝ (Set.Ioi 0) (fun z : ℝ ↦ (z ^ 2)⁻¹) := by
    simpa using (convexOn_zpow (𝕜 := ℝ) (-2))
  have h := hc.map_sum_le (t := Finset.univ) (w := fun _ : Fin p ↦ (p : ℝ)⁻¹) (p := R)
    (fun _ _ ↦ by positivity) (by simp [hp.ne'])
    (fun i _ ↦ div_pos (add_pos (hz i) (hz (e i))) (by norm_num))
  simp only [smul_eq_mul] at h
  rw [he]
  refine h.trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_inv]
  apply inv_anti₀ (mul_pos (hz i) (hz (e i)))
  unfold R
  nlinarith only [sq_nonneg (Z i - Z (e i))]

/-- Only the two cyclic pairs incident to the target row incur the
additional cost. This remains true for p=2, with two ordered pairs. -/
theorem traced_split (hp : 1 < p) (Z : Fin p → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hz : ∀ᵐ x ∂μ, ∀ i, 0 < Z i x)
    (W : Ω → ℝ≥0∞) (hW : Measurable W) (r : Fin p) {B Δ : ℝ≥0∞}
    (h : ∀ i j, i ≠ j → (∫⁻ x, W x * ENNReal.ofReal ((Z i x)⁻¹ * (Z j x)⁻¹) ∂μ) ≤
      B + (if i = r then Δ else 0) + (if j = r then Δ else 0)) :
    (∫⁻ x, W x * ENNReal.ofReal ((mean Z x ^ 2)⁻¹) ∂μ) ≤
      B + ENNReal.ofReal (2 / (p : ℝ)) * Δ := by
  have : NeZero p := ⟨by omega⟩
  let e := Equiv.addRight (1 : Fin p)
  let F (i : Fin p) (x : Ω) := W x * ENNReal.ofReal ((Z i x)⁻¹ * (Z (e i) x)⁻¹)
  let c := ENNReal.ofReal (p : ℝ)⁻¹
  let A (i : Fin p) : ℝ≥0∞ := if i = r then Δ else 0
  have hF (i : Fin p) : Measurable (F i) := by unfold F; fun_prop
  have he (i : Fin p) : i ≠ e i := by
    change i ≠ i + 1
    simp [show p ≠ 1 by omega]
  calc
    _ ≤ ∫⁻ x, ∑ i, c * F i x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hz] with x hx
      refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (reciprocal hx (by omega) e))).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (hx i).le) (inv_nonneg.mpr (hx (e i)).le))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity), mul_left_comm]
    _ = ∑ i, c * ∫⁻ x, F i x ∂μ := by
      have hm (i : Fin p) : Measurable (fun x ↦ c * F i x) := measurable_const.mul (hF i)
      rw [lintegral_finsetSum Finset.univ (fun i _ ↦ hm i)]
      exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul c (hF i)
    _ ≤ ∑ i, c * (B + A i + A (e i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl (h i (e i) (he i))
    _ = _ := by
      have hc : ∑ _ : Fin p, c = 1 := by
        unfold c
        rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
        simp [show p ≠ 0 by omega]
      have hA : ∑ i, A i = Δ := by simp [A]
      have htwo : ENNReal.ofReal (2 / (p : ℝ)) = c + c := by
        unfold c
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), div_eq_mul_inv, two_mul]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Equiv.sum_comp e A, hc, hA, one_mul, htwo, add_mul, add_assoc]

/-- When the target coincides with one member of a pair, use a fifth
moment on that row, leaving the other member in the common weight. -/
theorem fifth (W U V : Ω → ℝ≥0∞) (hW : Measurable W) (hU : Measurable U) (hV : Measurable V)
    {A : ℝ≥0∞} (hu : (∫⁻ x, W x * U x ^ 5 ∂μ) ≤ A) (hv : (∫⁻ x, W x * V x ^ 5 ∂μ) ≤ A) :
    (∫⁻ x, W x * (U x ^ 4 * V x) ∂μ) ≤ A := by
  have ha : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hb : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have sum : (4 / 5 + 1 / 5 : ℝ) = 1 := by norm_num
  have hm : Measurable (fun x ↦ W x * U x ^ 5) := by fun_prop
  have hn : Measurable (fun x ↦ W x * V x ^ 5) := by fun_prop
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hm.aemeasurable hn.aemeasurable ha hb sum
  refine le_trans (le_of_eq (lintegral_congr ?_)) (h.trans ?_)
  · intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb,
      ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul,
      show ((5 : ℕ) : ℝ) * (4 / 5) = ((4 : ℕ) : ℝ) by norm_num,
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_one,
      mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha hb, sum, ENNReal.rpow_one]
  · refine (mul_le_mul' (ENNReal.rpow_le_rpow hu ha) (ENNReal.rpow_le_rpow hv hb)).trans_eq ?_
    rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, sum, ENNReal.rpow_one]

def invRow (Z : Fin p → Ω → ℝ) (i : Fin p) (x : Ω) := ENNReal.ofReal (Z i x)⁻¹

/-- The fourth power belongs to row r. For pairs missing r, the input
uses three distinct rows with powers (4,1,1). A pair containing r uses
only two rows with powers (5,1). The prefix weight W is arbitrary. -/
theorem endpoint (hp : 1 < p) (Z : Fin p → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hz : ∀ᵐ x ∂μ, ∀ i, 0 < Z i x)
    (W U : Ω → ℝ≥0∞) (hW : Measurable W) (hU : Measurable U)
    (r : Fin p) {B Δ : ℝ≥0∞}
    (h₁ : ∀ i, i ≠ r → (∫⁻ x, W x * invRow Z i x * U x ^ 5 ∂μ) ≤ B + Δ)
    (h₂ : ∀ i, i ≠ r → (∫⁻ x, W x * invRow Z i x * invRow Z r x ^ 5 ∂μ) ≤ B + Δ)
    (h₃ : ∀ i j, i ≠ j → i ≠ r → j ≠ r →
      (∫⁻ x, W x * U x ^ 4 * (invRow Z i x * invRow Z j x) ∂μ) ≤ B) :
    (∫⁻ x, W x * U x ^ 4 * ENNReal.ofReal ((mean Z x ^ 2)⁻¹) ∂μ) ≤
      B + ENNReal.ofReal (2 / (p : ℝ)) * Δ := by
  have hm (i : Fin p) : Measurable (invRow Z i) := by unfold invRow; fun_prop
  have hPair (i : Fin p) (hi : i ≠ r) :
      (∫⁻ x, W x * U x ^ 4 * (invRow Z r x * invRow Z i x) ∂μ) ≤ B + Δ := by
    have h := fifth (fun x ↦ W x * invRow Z i x) U (invRow Z r)
      (hW.mul (hm i)) hU (hm r) (h₁ i hi) (h₂ i hi)
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) h
    ac_rfl
  refine traced_split hp Z hZ hz (fun x ↦ W x * U x ^ 4) (by fun_prop) r ?_
  intro i j hij
  have he : ∀ᵐ x ∂μ, ENNReal.ofReal ((Z i x)⁻¹ * (Z j x)⁻¹) =
      invRow Z i x * invRow Z j x := by
    filter_upwards [hz] with x hx
    exact ENNReal.ofReal_mul (inv_nonneg.mpr (hx i).le)
  rw [lintegral_congr_ae (he.mono fun x hx ↦ congrArg (fun v ↦ W x * U x ^ 4 * v) hx)]
  by_cases hi : i = r
  · subst i
    simpa [hij.symm] using hPair j hij.symm
  by_cases hj : j = r
  · subst j
    simpa only [ite_eq_right hi, add_zero, ite_true, mul_comm (invRow Z r _) (invRow Z i _)]
      using hPair i hi
  simpa [hi, hj] using h₃ i j hij hi hj

open QICLean.ComplexGaussian ProbabilityTheory

variable {I : Type*} [Fintype I] {d : ℕ}

/-- Reindex the actual Gaussian array to independent physical rows.
Functions assigned to one row may internally share that entire row. -/
theorem row_product (F : Fin p → Sample (Fin d × I) → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) :
    (∫⁻ x, ∏ i, F i (closedRowBlock i x) ∂law (Fin p × (Fin d × I))) =
      ∏ i, ∫⁻ z, F i z ∂law (Fin d × I) := by
  let n := Fintype.card (Fin d × I)
  let e : (Fin p × (Fin d × I)) ≃ Fin n × Fin p :=
    (Equiv.prodComm (Fin p) (Fin d × I)).trans ((Fintype.equivFin _).prodCongr (Equiv.refl _))
  let r := reindexSample (Fintype.equivFin (Fin d × I)).symm
  let f (i : Fin p) (z : Sample (Fin n)) := F i (r z)
  have hr : MeasurePreserving r (law (Fin n)) (law (Fin d × I)) :=
    reindexSample_measurePreserving _
  have hf (i : Fin p) : Measurable (f i) := (hF i).comp hr.measurable
  let Y (i : Fin p) (z : Fin p → Sample (Fin n)) := f i (z i)
  have hy (i : Fin p) : Measurable (Y i) := (hf i).comp (measurable_pi_apply i)
  have hprod : Measurable (fun z ↦ ∏ i, Y i z) := by fun_prop
  have hrow := (gaussianArrayColumns_measurePreserving n).comp (reindexSample_measurePreserving e)
  refine (hrow.lintegral_comp hprod).trans ?_
  have hInd : iIndepFun Y (gaussianColumnsLaw (Fin p) n) :=
    iIndepFun_pi (X := f) (fun i ↦ (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hInd hy]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : MeasurePreserving (fun z : Fin p → Sample (Fin n) ↦ z i)
      (gaussianColumnsLaw (Fin p) n) (law (Fin n)) := measurePreserving_eval _ i
  exact (hr.comp hi).lintegral_comp (hF i)

/-- Apply the single-row mixed moment only at the prefix row j. -/
theorem weighted_product (j : Fin p) {W : Sample (Fin d × I) → ℝ≥0∞} (hW : Measurable W)
    {P : ℝ≥0∞} (F : Fin p → Sample (Fin d × I) → ℝ≥0∞) (B : Fin p → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) (h : ∀ i, (∫⁻ z, F i z ∂law (Fin d × I)) ≤ B i)
    (hw : ∀ i, (∫⁻ z, W z * F i z ∂law (Fin d × I)) ≤ P * B i) :
    (∫⁻ x, W (closedRowBlock j x) * ∏ i, F i (closedRowBlock i x) ∂law (Fin p × (Fin d × I))) ≤
      P * ∏ i, B i := by
  let G (i : Fin p) (z : Sample (Fin d × I)) := (if i = j then W z else 1) * F i z
  have hG (i : Fin p) : Measurable (G i) := by
    by_cases hij : i = j
    · simp only [G, ite_eq_left hij]
      exact hW.mul (hF i)
    · simp only [G, ite_eq_right hij, one_mul]
      exact hF i
  have he (x : Sample (Fin p × (Fin d × I))) :
      ∏ i, G i (closedRowBlock i x) = W (closedRowBlock j x) * ∏ i, F i (closedRowBlock i x) := by
    unfold G
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← he]
  rw [row_product G hG]
  have hB : P * ∏ i, B i = ∏ i, (if i = j then P else 1) * B i := by
    rw [Finset.prod_mul_distrib]
    simp
  rw [hB]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  by_cases hij : i = j
  · simpa only [G, ite_eq_left hij] using hw i
  · simpa only [G, ite_eq_right hij, one_mul] using h i

variable {W U V T : Sample (Fin d × I) → ℝ≥0∞} {P A B C : ℝ≥0∞}

/-- One row must satisfy both bounds, since the prefix can select any row. -/
structure Bound (W : Sample (Fin d × I) → ℝ≥0∞) (P : ℝ≥0∞)
    (U : Sample (Fin d × I) → ℝ≥0∞) (A : ℝ≥0∞) : Prop where
  meas : Measurable U
  raw : (∫⁻ z, U z ∂law (Fin d × I)) ≤ A
  mixed : (∫⁻ z, W z * U z ∂law (Fin d × I)) ≤ P * A

theorem unit_bound (hw : (∫⁻ z, W z ∂law (Fin d × I)) ≤ P) : Bound W P (fun _ ↦ 1) 1 := by
  exact ⟨measurable_const, by simp, by simpa using hw⟩

theorem two_rows (hw : Measurable W) (h₀ : (∫⁻ z, W z ∂law (Fin d × I)) ≤ P)
    (j : Fin p) {r k : Fin p} (hrk : r ≠ k) (hu : Bound W P U A) (hv : Bound W P V B) :
    (∫⁻ x, W (closedRowBlock j x) * (U (closedRowBlock r x) * V (closedRowBlock k x))
      ∂law (Fin p × (Fin d × I))) ≤ P * (A * B) := by
  let F (i : Fin p) (z : Sample (Fin d × I)) := (if i = r then U z else 1) * (if i = k then V z else 1)
  let b (i : Fin p) := (if i = r then A else 1) * (if i = k then B else 1)
  have hb (i : Fin p) : Bound W P (F i) (b i) := by
    by_cases hir : i = r
    · subst i
      simpa [F, b, hrk] using hu
    by_cases hik : i = k
    · simpa [F, b, hir, hik, hrk.symm] using hv
    simpa [F, b, hir, hik] using unit_bound h₀
  have h := weighted_product j hw F b (fun i ↦ (hb i).meas) (fun i ↦ (hb i).raw) (fun i ↦ (hb i).mixed)
  simp only [F, b, Finset.prod_mul_distrib] at h
  simpa using h

theorem three_rows (hw : Measurable W) (h₀ : (∫⁻ z, W z ∂law (Fin d × I)) ≤ P)
    (j : Fin p) {r k l : Fin p} (hrk : r ≠ k) (hrl : r ≠ l) (hkl : k ≠ l)
    (hu : Bound W P U A) (hv : Bound W P V B) (ht : Bound W P T C) :
    (∫⁻ x, W (closedRowBlock j x) * (U (closedRowBlock r x) * V (closedRowBlock k x) * T (closedRowBlock l x))
      ∂law (Fin p × (Fin d × I))) ≤ P * (A * B * C) := by
  let F (i : Fin p) (z : Sample (Fin d × I)) :=
    (if i = r then U z else 1) * (if i = k then V z else 1) * (if i = l then T z else 1)
  let b (i : Fin p) := (if i = r then A else 1) * (if i = k then B else 1) * (if i = l then C else 1)
  have hb (i : Fin p) : Bound W P (F i) (b i) := by
    by_cases hir : i = r
    · subst i
      simpa [F, b, hrk, hrl] using hu
    by_cases hik : i = k
    · subst i
      simpa [F, b, hrk.symm, hkl] using hv
    by_cases hil : i = l
    · simpa [F, b, hir, hik, hil, hrl.symm, hkl.symm] using ht
    simpa [F, b, hir, hik, hil] using unit_bound h₀
  have h := weighted_product j hw F b (fun i ↦ (hb i).meas) (fun i ↦ (hb i).raw) (fun i ↦ (hb i).mixed)
  simp only [F, b, Finset.prod_mul_distrib] at h
  simpa using h

/-- Array bound before averaging the prefix and numerator rows. Opposite
ends of a pair are distinct even for p = 2. The prefix row j can equal
any of the denominator rows or the numerator row r. -/
theorem endpoint_rows (hp : 1 < p) (j r : Fin p)
    (hw : Measurable W) (h₀ : (∫⁻ z, W z ∂law (Fin d × I)) ≤ P)
    (Z : Sample (Fin d × I) → ℝ) (hZ : Measurable Z)
    (hz : ∀ᵐ z ∂law (Fin d × I), 0 < Z z) (hu : Measurable U)
    {D₁ D₄ D₅ Δ : ℝ≥0∞}
    (h₁ : Bound W P (fun z ↦ ENNReal.ofReal ((Z z)⁻¹)) D₁)
    (h₄ : Bound W P (fun z ↦ U z ^ 4) D₄)
    (h₅ : Bound W P (fun z ↦ U z ^ 5) D₅)
    (h₅z : Bound W P (fun z ↦ ENNReal.ofReal ((Z z)⁻¹) ^ 5) D₅)
    (hd : P * (D₁ * D₅) ≤ P * (D₄ * D₁ * D₁) + Δ) :
    let R (i : Fin p) (x : Sample (Fin p × (Fin d × I))) := Z (closedRowBlock i x)
    (∫⁻ x, W (closedRowBlock j x) * U (closedRowBlock r x) ^ 4 *
      ENNReal.ofReal ((mean R x ^ 2)⁻¹) ∂law (Fin p × (Fin d × I))) ≤
        P * (D₄ * D₁ * D₁) + ENNReal.ofReal (2 / (p : ℝ)) * Δ := by
  intro R
  have hm (i : Fin p) := closedRowBlock_measurePreserving (I := I) (d := d) i
  have hpos : ∀ᵐ x ∂law (Fin p × (Fin d × I)), ∀ i, 0 < R i x :=
    ae_all_iff.mpr fun i ↦ (hm i).quasiMeasurePreserving.ae hz
  refine endpoint hp R (fun i ↦ hZ.comp (hm i).measurable) hpos
    (fun x ↦ W (closedRowBlock j x)) (fun x ↦ U (closedRowBlock r x))
    (hw.comp (hm j).measurable) (hu.comp (hm r).measurable) r ?_ ?_ ?_
  · intro i hi
    simpa only [invRow, R, mul_assoc] using (two_rows hw h₀ j hi h₁ h₅).trans hd
  · intro i hi
    simpa only [invRow, R, mul_assoc] using (two_rows hw h₀ j hi h₁ h₅z).trans hd
  · intro i k hik hi hk
    simpa only [invRow, R, mul_assoc] using three_rows hw h₀ j hi.symm hk.symm hik h₄ h₁ h₁

end PEPSProofs.ReadoutBorn.RowPair
