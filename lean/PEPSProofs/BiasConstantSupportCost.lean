import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The fractional support bound `bias:eq:supportcost` at `m = 2`, `q = 3/2`.
We take the activity and the two deletion moment bounds as inputs.
The argument works for any common measure, including the conditional law
given the exterior of the marked component. -/

open MeasureTheory

noncomputable section

namespace PEPSProofs.BiasConstant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem weighted_holder {f g : Ω → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Integrable (fun x ↦ f x ^ u * g x ^ v) μ ∧
      (∫ x, f x ^ u * g x ^ v ∂μ) ≤ (∫ x, f x ∂μ) ^ u * (∫ x, g x ∂μ) ^ v := by
  have aux {a : Ω → ℝ} {t : ℝ} (ht : 0 < t) (ha : Integrable a μ)
      (ha₀ : ∀ᵐ x ∂μ, 0 ≤ a x) :
      MemLp (fun x ↦ a x ^ t) (ENNReal.ofReal t⁻¹) μ := by
    refine (integrable_norm_rpow_iff (ha.aemeasurable.pow_const t).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ht)) ENNReal.ofReal_ne_top).mp ?_
    refine ha.congr ?_
    filter_upwards [ha₀] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), ENNReal.toReal_ofReal
      (inv_nonneg.mpr ht.le), Real.rpow_rpow_inv hx ht.ne']
  have hf' := aux hu hf hf₀
  have hg' := aux hv hg hg₀
  have h := Real.HolderConjugate.inv_inv hu hv huv
  let _ := h.ennrealOfReal
  refine ⟨hf'.integrable_mul hg', ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg h
    (hf₀.mono fun _ hx ↦ Real.rpow_nonneg hx u)
    (hg₀.mono fun _ hx ↦ Real.rpow_nonneg hx v) hf' hg'
  have heq {a : Ω → ℝ} {t : ℝ} (ht : 0 < t) (ha : ∀ᵐ x ∂μ, 0 ≤ a x) :
      (∫ x, (a x ^ t) ^ t⁻¹ ∂μ) = ∫ x, a x ∂μ :=
    integral_congr_ae (ha.mono fun _ hx ↦ Real.rpow_rpow_inv hx ht.ne')
  simpa only [one_div, inv_inv, heq hu hf₀, heq hv hg₀] using hh

private theorem term_factorization {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |t / 2 * x * y| ^ (6 / 11 : ℝ) =
      (2 : ℝ) ^ (-(6 / 11) : ℝ) *
        ((|t| ^ 2) ^ (3 / 11 : ℝ) *
          (((x ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) * (y ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ)) ^
            (8 / 11 : ℝ))) := by
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg hx, abs_of_nonneg hy, Real.mul_rpow (by positivity) hy,
    Real.mul_rpow (by positivity) hx, Real.div_rpow (abs_nonneg _) (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
    ← Real.rpow_natCast_mul (abs_nonneg t), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hx, ← Real.rpow_mul hy]
  norm_num
  ring

/-- Cauchy–Schwarz charges each of the two deletion paths at half its length. -/
private theorem deletion_pair {f g : Ω → ℝ} {c : ℝ} {d k₁ k₂ : ℕ}
    (hc : 0 ≤ c) (hk : k₁ + k₂ = 2 * d)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf' : (∫ x, f x ∂μ) ≤ c ^ k₁) (hg' : (∫ x, g x ∂μ) ≤ c ^ k₂) :
    Integrable (fun x ↦ f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ)) μ ∧
      (∫ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ) ≤ c ^ d := by
  have hh := weighted_holder (u := 1 / 2) (v := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) hf hg hf₀ hg₀
  refine ⟨hh.1, hh.2.trans ?_⟩
  calc
    _ ≤ (c ^ k₁) ^ (1 / 2 : ℝ) * (c ^ k₂) ^ (1 / 2 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (integral_nonneg_of_ae hf₀) hf' (by norm_num))
        (Real.rpow_le_rpow (integral_nonneg_of_ae hg₀) hg' (by norm_num))
        (Real.rpow_nonneg (integral_nonneg_of_ae hg₀) _) (by positivity)
    _ = c ^ d := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← pow_add, hk,
        ← Real.rpow_natCast_mul hc, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) * d * (1 / 2) = d by ring, Real.rpow_natCast]

/-- One marked component in either direction of the cross-ratio, as in
`bias:eq:supportcost` and the proof of `bias:prop:partialsix`. The activity
is signed. The ratios are absolute values and need only be nonnegative
almost everywhere. The two deletion paths need not be independent. -/
theorem support_cost {T R₁ R₂ : Ω → ℝ} {n k₁ k₂ : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hk : k₁ + k₂ = 2 * (n - 1))
    (h₁ : ∀ᵐ x ∂μ, 0 ≤ R₁ x) (h₂ : ∀ᵐ x ∂μ, 0 ≤ R₂ x)
    (hT : Integrable (fun x ↦ |T x| ^ 2) μ)
    (hR₁ : Integrable (fun x ↦ R₁ x ^ (3 / 2 : ℝ)) μ)
    (hR₂ : Integrable (fun x ↦ R₂ x ^ (3 / 2 : ℝ)) μ)
    (bT : (∫ x, |T x| ^ 2 ∂μ) ≤ a ^ 2)
    (b₁ : (∫ x, R₁ x ^ (3 / 2 : ℝ) ∂μ) ≤ (1.368 : ℝ) ^ k₁)
    (b₂ : (∫ x, R₂ x ^ (3 / 2 : ℝ) ∂μ) ≤ (1.368 : ℝ) ^ k₂) :
    Integrable (fun x ↦ |T x / 2 * R₁ x * R₂ x| ^ (6 / 11 : ℝ)) μ ∧
      (∫ x, |T x / 2 * R₁ x * R₂ x| ^ (6 / 11 : ℝ) ∂μ) ≤
        (2 : ℝ) ^ (-(6 / 11) : ℝ) * a ^ (6 / 11 : ℝ) *
          (1.368 : ℝ) ^ ((8 / 11 : ℝ) * ↑(n - 1)) := by
  let G (x : Ω) := (R₁ x ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
    (R₂ x ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ)
  have hG := deletion_pair (c := 1.368) (by norm_num) hk hR₁ hR₂
    (h₁.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    (h₂.mono fun _ hx ↦ Real.rpow_nonneg hx _) b₁ b₂
  have hG₀ : ∀ᵐ x ∂μ, 0 ≤ G x := by
    filter_upwards [h₁, h₂] with x hx hy
    unfold G
    positivity
  have hT₀ : ∀ᵐ x ∂μ, 0 ≤ |T x| ^ 2 := ae_of_all _ (fun _ ↦ sq_nonneg _)
  have hh := weighted_holder (u := 3 / 11) (v := 8 / 11) (by norm_num) (by norm_num)
    (by norm_num) hT hG.1 hT₀ hG₀
  have heq : (fun x ↦ |T x / 2 * R₁ x * R₂ x| ^ (6 / 11 : ℝ)) =ᵐ[μ]
      fun x ↦ (2 : ℝ) ^ (-(6 / 11) : ℝ) * ((|T x| ^ 2) ^ (3 / 11 : ℝ) *
        G x ^ (8 / 11 : ℝ)) := by
    filter_upwards [h₁, h₂] with x hx hy
    exact term_factorization hx hy
  refine ⟨(hh.1.const_mul _).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hh.2.trans ?_) (by positivity)
  have ht := Real.rpow_le_rpow (integral_nonneg_of_ae hT₀) bT
    (by norm_num : (0 : ℝ) ≤ 3 / 11)
  have hg := Real.rpow_le_rpow (integral_nonneg_of_ae hG₀) hG.2
    (by norm_num : (0 : ℝ) ≤ 8 / 11)
  rw [← Real.rpow_natCast_mul ha, Nat.cast_ofNat,
    show (2 : ℝ) * (3 / 11) = 6 / 11 by norm_num] at ht
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1.368), mul_comm _ (8 / 11 : ℝ)] at hg
  exact mul_le_mul ht hg (Real.rpow_nonneg (integral_nonneg_of_ae hG₀) _) (by positivity)

/-- Sum the support estimates for either direction. Pointwise domination
suffices, so signs of the components can be discarded before summing. -/
theorem support_sum {ι : Type*} (S : Finset ι) {Q : Ω → ℝ}
    (hQ : AEMeasurable Q μ) (term : ι → Ω → ℝ) (cost : ι → ℝ)
    (hexp : ∀ᵐ x ∂μ, |Q x - 1| ≤ ∑ i ∈ S, |term i x|)
    (h : ∀ i ∈ S, Integrable (fun x ↦ |term i x| ^ (6 / 11 : ℝ)) μ ∧
      (∫ x, |term i x| ^ (6 / 11 : ℝ) ∂μ) ≤ cost i) :
    Integrable (fun x ↦ |Q x - 1| ^ (6 / 11 : ℝ)) μ ∧
      (∫ x, |Q x - 1| ^ (6 / 11 : ℝ) ∂μ) ≤ ∑ i ∈ S, cost i := by
  classical
  have hpow (A : Finset ι) (x : Ω) :
      (∑ i ∈ A, |term i x|) ^ (6 / 11 : ℝ) ≤ ∑ i ∈ A, |term i x| ^ (6 / 11 : ℝ) := by
    induction A using Finset.induction_on with
    | empty => norm_num
    | @insert i B hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (Real.rpow_add_le_add_rpow (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 6 / 11) (by norm_num)).trans (add_le_add_right ih _)
  have hpt : ∀ᵐ x ∂μ, |Q x - 1| ^ (6 / 11 : ℝ) ≤ ∑ i ∈ S, |term i x| ^ (6 / 11 : ℝ) :=
    hexp.mono fun x hx ↦ (Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)).trans (hpow S x)
  have hsum := integrable_finsetSum S (fun i hi ↦ (h i hi).1)
  have hm := (continuous_abs.measurable.comp_aemeasurable (hQ.sub_const 1)).pow_const (6 / 11 : ℝ)
  have hi := hsum.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpt
  refine ⟨hi, (integral_mono_ae hi hsum hpt).trans ?_⟩
  rw [integral_finsetSum S (fun i hi ↦ (h i hi).1)]
  exact Finset.sum_le_sum fun i hi ↦ (h i hi).2

/-- The pointwise logarithm estimate following `bias:eq:supportcost`. -/
theorem abs_log_le_fractional {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    s * |Real.log q| ≤ |q - 1| ^ s + |q⁻¹ - 1| ^ s := by
  have aux {t : ℝ} (ht : 1 ≤ t) : s * Real.log t ≤ |t - 1| ^ s := by
    have ht₀ := zero_lt_one.trans_le ht
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht₀ s)
    rw [Real.log_rpow ht₀] at h
    have hpow := Real.rpow_add_le_add_rpow zero_le_one (sub_nonneg.mpr ht) hs hs₁
    rw [Real.one_rpow, add_sub_cancel] at hpow
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  rcases le_total 1 q with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    exact (aux h).trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_nonpos (Real.log_nonpos hq.le h), ← Real.log_inv]
    exact (aux (one_le_inv₀ hq |>.mpr h)).trans (le_add_of_nonneg_left (by positivity))

/-- Apply the two fractional estimates (e.g. from `support_sum`) to obtain
the integrability and mean bound for the log used in `bias:prop:partialsix`. -/
theorem log_bound_of_fractional {Q : Ω → ℝ} {s A B : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hQ : AEMeasurable Q μ) (hpos : ∀ᵐ x ∂μ, 0 < Q x)
    (hf : Integrable (fun x ↦ |Q x - 1| ^ s) μ ∧ (∫ x, |Q x - 1| ^ s ∂μ) ≤ A)
    (hg : Integrable (fun x ↦ |(Q x)⁻¹ - 1| ^ s) μ ∧ (∫ x, |(Q x)⁻¹ - 1| ^ s ∂μ) ≤ B) :
    Integrable (fun x ↦ Real.log (Q x)) μ ∧
      (∫ x, |Real.log (Q x)| ∂μ) ≤ (A + B) / s := by
  have hpt : ∀ᵐ x ∂μ, |Real.log (Q x)| ≤ (|Q x - 1| ^ s + |(Q x)⁻¹ - 1| ^ s) / s := by
    filter_upwards [hpos] with x hx
    rw [le_div_iff₀ hs, mul_comm]
    exact abs_log_le_fractional hx hs.le hs₁
  have hi : Integrable (fun x ↦ (|Q x - 1| ^ s + |(Q x)⁻¹ - 1| ^ s) / s) μ :=
    (hf.1.add hg.1).div_const s
  have hlog : Integrable (fun x ↦ Real.log (Q x)) μ := by
    refine hi.mono' hQ.log.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hpt
  refine ⟨hlog, (integral_mono_ae hlog.abs hi hpt).trans ?_⟩
  rw [integral_div, integral_add hf.1 hg.1]
  exact div_le_div_of_nonneg_right (add_le_add hf.2 hg.2) hs.le

end PEPSProofs.BiasConstant

end
