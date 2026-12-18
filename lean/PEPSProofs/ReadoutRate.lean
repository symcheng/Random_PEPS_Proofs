import PEPSProofs.ReadoutGamma
import PEPSProofs.FiniteCertificates

/-! Large-bond analytic bounds on the readout activity and cavity charges.
The local charges agree with those in the rational finite-size check. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

def spinCharge (d : ℝ) : ℝ := 1 + 6 / d + 10 / d ^ 2 + 4 / d ^ 3

def inverseFourth (d : ℝ) : ℝ := (1 - 1 / d)⁻¹ * (1 - 2 / d)⁻¹ * (1 - 3 / d)⁻¹ * (1 - 4 / d)⁻¹

def cavityCharge (d : ℝ) : ℝ := (inverseFourth d * inverseFourth (2 * d)) ^ (1 / 4 : ℝ)

def purity (q : ℝ) : ℝ := (1 - q) ^ 2 + q ^ 2

def decayParameter (q : ℝ) : ℝ := -Real.log (purity q)

theorem spinCharge_ofRat (d : ℚ) : spinCharge d = (Readout.spin true d : ℚ) := by
  simp only [spinCharge, Readout.spin, ite_true]
  push_cast
  rfl

theorem inverseFourth_eq (d : ℝ) (hd : 4 < d) :
    inverseFourth d = d ^ 4 / ((d - 1) * (d - 2) * (d - 3) * (d - 4)) := by
  unfold inverseFourth
  have h₀ : d ≠ 0 := by linarith
  have h₁ : d - 1 ≠ 0 := by linarith
  have h₂ : d - 2 ≠ 0 := by linarith
  have h₃ : d - 3 ≠ 0 := by linarith
  have h₄ : d - 4 ≠ 0 := by linarith
  rw [show 1 - 1 / d = (d - 1) / d by field_simp,
    show 1 - 2 / d = (d - 2) / d by field_simp,
    show 1 - 3 / d = (d - 3) / d by field_simp,
    show 1 - 4 / d = (d - 4) / d by field_simp]
  field_simp

theorem log_spinCharge_le {d : ℝ} (hd : 0 < d) : Real.log (spinCharge d) ≤ 6 / d := by
  have h₁ : 0 < 1 + 1 / d := by positivity
  have h₂ : 0 < 1 + 2 / d := by positivity
  have h₃ : 0 < 1 + 3 / d := by positivity
  have h_bound : spinCharge d ≤ (1 + 1 / d) * (1 + 2 / d) * (1 + 3 / d) := by
    have h_eq : (1 + 1 / d) * (1 + 2 / d) * (1 + 3 / d) - spinCharge d = 1 / d ^ 2 + 2 / d ^ 3 := by
      unfold spinCharge
      ring
    linarith [show 0 ≤ 1 / d ^ 2 + 2 / d ^ 3 by positivity]
  calc
    _ ≤ Real.log ((1 + 1 / d) * (1 + 2 / d) * (1 + 3 / d)) :=
      Real.log_le_log (by unfold spinCharge; positivity) h_bound
    _ ≤ _ := by
      rw [Real.log_mul (mul_ne_zero h₁.ne' h₂.ne') h₃.ne', Real.log_mul h₁.ne' h₂.ne']
      have hlog₁ : Real.log (1 + 1 / d) ≤ 1 / d := by linarith only [Real.log_le_sub_one_of_pos h₁]
      have hlog₂ : Real.log (1 + 2 / d) ≤ 2 / d := by linarith only [Real.log_le_sub_one_of_pos h₂]
      have hlog₃ : Real.log (1 + 3 / d) ≤ 3 / d := by linarith only [Real.log_le_sub_one_of_pos h₃]
      calc
        _ ≤ 1 / d + 2 / d + 3 / d := add_le_add (add_le_add hlog₁ hlog₂) hlog₃
        _ = _ := by ring

private theorem inverseFourth_pos {d : ℝ} (hd : 4 < d) : 0 < inverseFourth d := by
  rw [inverseFourth_eq d hd]
  exact div_pos (by positivity) (by
    have h₁ : 0 < d - 1 := by linarith
    have h₂ : 0 < d - 2 := by linarith
    have h₃ : 0 < d - 3 := by linarith
    have h₄ : 0 < d - 4 := by linarith
    positivity)

private theorem log_single_inverse_le {d t : ℝ} (hd : 4 < d) (ht0 : 0 ≤ t) (ht : t ≤ 4) :
    Real.log (1 - t / d)⁻¹ ≤ t / (d - 4) := by
  have hd0 : 0 < d := by linarith
  have hd4 : 0 < d - 4 := by linarith
  have hdt : 0 < d - t := by linarith
  have h_inv : (1 - t / d)⁻¹ = d / (d - t) := by field_simp
  calc
    _ ≤ (1 - t / d)⁻¹ - 1 := Real.log_le_sub_one_of_pos (h_inv ▸ div_pos hd0 hdt)
    _ = t / (d - t) := by rw [h_inv]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left ht0 hd4 (by linarith)

theorem log_inverseFourth_le {d : ℝ} (hd : 4 < d) : Real.log (inverseFourth d) ≤ 10 / (d - 4) := by
  have h_pos (t : ℝ) (ht : t ≤ 4) : 0 < (1 - t / d)⁻¹ := by
    have hd0 : 0 < d := by linarith
    apply inv_pos.mpr
    rw [sub_pos, div_lt_iff₀ hd0, one_mul]
    exact ht.trans_lt hd
  have h₁ := h_pos 1 (by norm_num)
  have h₂ := h_pos 2 (by norm_num)
  have h₃ := h_pos 3 (by norm_num)
  have h₄ := h_pos 4 (by norm_num)
  rw [inverseFourth, Real.log_mul (mul_ne_zero (mul_ne_zero h₁.ne' h₂.ne') h₃.ne') h₄.ne',
    Real.log_mul (mul_ne_zero h₁.ne' h₂.ne') h₃.ne', Real.log_mul h₁.ne' h₂.ne']
  have hlog₁ := log_single_inverse_le hd (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  have hlog₂ := log_single_inverse_le hd (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have hlog₃ := log_single_inverse_le hd (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
  have hlog₄ := log_single_inverse_le hd (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
  calc
    _ ≤ 1 / (d - 4) + 2 / (d - 4) + 3 / (d - 4) + 4 / (d - 4) :=
      add_le_add (add_le_add (add_le_add hlog₁ hlog₂) hlog₃) hlog₄
    _ = _ := by ring

theorem log_cavityCharge_le {d : ℝ} (hd : 64 ≤ d) : Real.log (cavityCharge d) ≤ 4 / d := by
  have hd0 : 0 < d := by linarith
  have hd₁ : 4 < d := by linarith
  have hd₂ : 4 < 2 * d := by linarith
  have h₁ : 10 / (d - 4) ≤ (32 / 3 : ℝ) / d := by
    rw [div_le_div_iff₀ (by linarith) hd0]
    linarith
  have h₂ : 10 / (2 * d - 4) ≤ (160 / 31 : ℝ) / d := by
    rw [div_le_div_iff₀ (by linarith) hd0]
    linarith
  have hi := inverseFourth_pos hd₁
  have hi₂ := inverseFourth_pos hd₂
  rw [cavityCharge, Real.log_rpow (mul_pos hi hi₂), Real.log_mul hi.ne' hi₂.ne']
  have h_num : (1 / 4 : ℝ) * ((32 / 3 : ℝ) / d + (160 / 31 : ℝ) / d) ≤ 4 / d := by
    rw [← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hd0]
    norm_num
  linarith [log_inverseFourth_le hd₁, log_inverseFourth_le hd₂]

/-- If the clean support log bound has been obtained, this is the elementary
large-bond threshold comparison used in the paper. -/
theorem largeBond_log_rate_le {d q rate : ℝ} (hd : 64 ≤ d)
    (h_decay : 48 ≤ d ^ 2 * decayParameter q)
    (hrate : Real.log rate ≤ -decayParameter q / 2 + 12 / d ^ 2) :
    Real.log rate ≤ -decayParameter q / 4 := by
  have hd0 : 0 < d ^ 2 := sq_pos_of_pos (by linarith)
  have h_small : 12 / d ^ 2 ≤ decayParameter q / 4 := by
    rw [div_le_div_iff₀ hd0 (by norm_num)]
    nlinarith
  linarith

end PEPSProofs.ReadoutBorn
