import PEPSProofs.BiasConstantFrontCertificate
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Positivity

/-! Discounts for the two branches of the frontier count in `bias:thm:constant`. -/

namespace PEPSProofs.BiasConstant.Front

/-- Reserve the first `d` factors of `r`. Each remaining factor costs at most
`s` even after division by `u`. Surplus contacts may be charged at `u`. -/
private theorem contact_discount (p q e d n m : ℕ) (hp : d ≤ p) (hd : d ≤ n)
    (hn : n ≤ p + q) (hm : m ≤ p + q + e) :
    r ^ p * s ^ q * u ^ e / u ^ (p - d) ≤ r ^ d * s ^ (n - d) * u ^ (m - n) := by
  have hr : 0 ≤ r := by norm_num [r]
  have hs : 0 ≤ s := by norm_num [s]
  have hu : 0 ≤ u := by norm_num [u]
  have hrs : r / u ≤ s := by norm_num [r, u, s]
  have hsu : s ≤ u := by norm_num [s, u]
  have hu₁ : u ≤ 1 := by norm_num [u]
  rw [show r ^ p = r ^ d * r ^ (p - d) by rw [← pow_add, Nat.add_sub_of_le hp],
    ← div_mul_eq_mul_div, ← div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr d)
  calc
    _ ≤ s ^ (p - d) * (s ^ q * u ^ e) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hr hu) hrs _) (by positivity)
    _ = s ^ (n - d) * (s ^ (p + q - n) * u ^ e) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
        show p - d + q = n - d + (p + q - n) by omega]
    _ ≤ s ^ (n - d) * (u ^ (p + q - n) * u ^ e) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsu _) (pow_nonneg hu _))
        (pow_nonneg hs _)
    _ ≤ _ := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu₁ (by omega)) (pow_nonneg hs _)

/-- The sum of the reject and accept branch weights is bounded by the
current weight whenever the contact and reach lower bounds hold. -/
theorem branch_bound (h j k l d p q e : ℕ) (hh : 1 ≤ h) (hs : h + j + k + l = 4)
    (hd : d ≤ l) (hp : d ≤ p) (hf : forced h l ≤ p + q) (hm : reach h l ≤ p + q + e) :
    s ^ j + a * c ^ (h - 1) * t ^ j * f ^ l * r ^ p * s ^ q * u ^ e / u ^ (p - d) ≤
      f * t ^ (h - 1) * r ^ j * s ^ k * u ^ d := by
  refine le_trans (add_le_add_right ?_ _) (local_certificate h j k l d hh hs hd)
  have h₀ : 0 ≤ a * c ^ (h - 1) * t ^ j * f ^ l := by
    unfold a c t f
    positivity
  have hdisc := contact_discount p q e d (contacts h l d) (reach h l) hp
    (le_max_right _ _) (max_le hf (by omega)) hm
  simpa only [mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left hdisc h₀

end PEPSProofs.BiasConstant.Front
