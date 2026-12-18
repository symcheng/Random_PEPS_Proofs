import PEPSProofs.AmplitudeFinitePowersFormal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Formal cancellation in the proof of `amp:thm:finitepowers`. The series variable
is the auxiliary variable y marking the boundary weights of the patches. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

private theorem derivative_dvd_iff (n : ℕ) {f : ℝ⟦X⟧} (hf : constantCoeff f = 0) :
    X ^ n ∣ d⁄dX f ↔ X ^ (n + 1) ∣ f := by
  rw [X_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · rintro hd (_ | m) hm
    · exact (coeff_zero_eq_constantCoeff_apply _).trans hf
    · have h := hd m (Nat.lt_of_succ_lt_succ hm)
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
  · intro h m hm
    rw [coeff_derivative, h (m + 1) (Nat.succ_lt_succ hm), zero_mul]

/-- The paper's Taylor polynomial E_j, retained as a formal series. -/
def taylorFactor (j : ℕ) (u : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  (↑(trunc (j + 1) (exp ℝ)) : ℝ⟦X⟧).subst (-u)

private theorem taylorFactor_constant (j : ℕ) {u : ℝ⟦X⟧} (hu : constantCoeff u = 0) :
    constantCoeff (taylorFactor j u) = 1 := by
  have hz : MvPowerSeries.constantCoeff (-u) = 0 := by
    rw [← constantCoeff_eq, map_neg, hu, neg_zero]
  rw [taylorFactor, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hz,
    ← coeff_zero_eq_constantCoeff_apply, coeff_coe_trunc_of_lt (Nat.succ_pos j),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, map_one]

private theorem exp_trunc_residual (j : ℕ) :
    let E : ℝ⟦X⟧ := trunc (j + 1) (exp ℝ)
    X ^ j ∣ E - d⁄dX E := by
  dsimp only
  rw [derivative_coe, ← trunc_derivative, derivative_exp, X_pow_dvd_iff]
  intro i hi
  rw [map_sub, coeff_coe_trunc_of_lt (Nat.lt_succ_of_lt hi),
    coeff_coe_trunc_of_lt hi, sub_self]

private theorem taylorFactor_residual (j : ℕ) {u : ℝ⟦X⟧} (hu : constantCoeff u = 0) :
    X ^ j ∣ d⁄dX (taylorFactor j u) + taylorFactor j u * d⁄dX u := by
  have hz : constantCoeff (-u) = 0 := by rw [map_neg, hu, neg_zero]
  have hs := HasSubst.of_constantCoeff_zero' hz
  have h := map_dvd (substAlgHom hs) (exp_trunc_residual j)
  rw [map_pow, substAlgHom_X, map_sub] at h
  rw [taylorFactor, derivative_subst hs, map_neg, mul_neg, neg_add_eq_sub,
    ← sub_mul, ← coe_substAlgHom hs]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) j).trans h) _

variable {ι : Type*}

/-- The derivative error still starts at degree j after any finite number of factors. -/
private theorem prod_residual (j : ℕ) (s : Finset ι) (u : ι → ℝ⟦X⟧)
    (hu : ∀ i ∈ s, constantCoeff (u i) = 0) :
    X ^ j ∣ d⁄dX (∏ i ∈ s, taylorFactor j (u i)) +
      (∏ i ∈ s, taylorFactor j (u i)) * d⁄dX (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := taylorFactor_residual j (hu a (Finset.mem_insert_self a s))
    have hs := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul]
    convert dvd_add (dvd_mul_of_dvd_left ha' (∏ i ∈ s, taylorFactor j (u i)))
      (dvd_mul_of_dvd_left hs (taylorFactor j (u a))) using 1
    ring

/-- Formal cancellation through degree h−1 for any finite decomposition of the
retained logarithm. The summands can have equal weights. No positivity or
analytic convergence is needed for this identity. -/
theorem correction_cancels {Z : ℝ⟦X⟧} (hZ : constantCoeff Z = 1)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) (s : Finset ι) (u : ι → ℝ⟦X⟧)
    (hu : ∀ i ∈ s, constantCoeff (u i) = 0)
    (hlog : X ^ h ∣ logOf Z - ∑ i ∈ s, u i) :
    X ^ h ∣ Z * (∏ i ∈ s, taylorFactor j (u i)) - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  let W := ∏ i ∈ s, taylorFactor j (u i)
  have hW : constantCoeff W = 1 := by
    unfold W
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi ↦ taylorFactor_constant j (hu i hi)
  have h0 : constantCoeff (logOf Z - ∑ i ∈ s, u i) = 0 := by
    rw [map_sub, constantCoeff_logOf hZ, map_sum, Finset.sum_eq_zero hu, sub_zero]
  have hd := (derivative_dvd_iff n h0).mpr hlog
  rw [map_sub] at hd
  have hp := (pow_dvd_pow X (Nat.le_of_succ_le hj)).trans (prod_residual j s u hu)
  change X ^ (n + 1) ∣ Z * W - 1
  apply (derivative_dvd_iff n (by rw [map_sub, map_mul, hZ, hW, map_one, one_mul, sub_self])).mp
  rw [map_sub, derivative_one, sub_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    ← derivative_logOf_mul hZ]
  convert dvd_add (dvd_mul_of_dvd_left hd (Z * W)) (dvd_mul_of_dvd_left hp Z) using 1
  dsimp only [W]
  ring

section Symbolic

/-- One variable per patch. Distinct powers of a patch variable record repetitions. -/
abbrev PatchSeries (ι : Type*) := (MvPolynomial ι ℚ)⟦X⟧

variable (Z : PatchSeries ι) (z : ι → ℝ)

/-- Evaluate the patch variables, keeping the weight variable formal. -/
def specialize (F : PatchSeries ι) (v : ι → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) v) F

theorem specialize_logOf (hZ : constantCoeff Z = 1) :
    specialize (logOf Z) z = logOf (specialize Z z) := by
  exact map_logOf (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) z) hZ

/-- All nonzero monomials of the formal logarithm strictly below weight h. -/
def retainedTerms (h : ℕ) : Finset (Σ _ : ℕ, ι →₀ ℕ) :=
  (Finset.range h).sigma fun n ↦ (coeff n (logOf Z)).support

/-- A rational coefficient times a monomial in the patch values. -/
def logValue (a : Σ _ : ℕ, ι →₀ ℕ) : ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) z
    (MvPolynomial.monomial a.2 ((coeff a.1 (logOf Z)).coeff a.2))

theorem retained_weight {h : ℕ} (hZ : constantCoeff Z = 1)
    {a : Σ _ : ℕ, ι →₀ ℕ} (ha : a ∈ retainedTerms Z h) :
    0 < a.1 ∧ a.1 < h := by
  obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp ha
  refine ⟨Nat.pos_of_ne_zero fun e ↦ ?_, Finset.mem_range.mp ha⟩
  rw [e, coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf hZ] at hb
  simp at hb

theorem retained_log_dvd (h : ℕ) (hZ : constantCoeff Z = 1) :
    X ^ h ∣ logOf (specialize Z z) -
      ∑ a ∈ retainedTerms Z h, monomial a.1 (logValue Z z a) := by
  rw [← specialize_logOf Z z hZ, X_pow_dvd_iff]
  intro n hn
  rw [map_sub, sub_eq_zero, specialize, coeff_map, retainedTerms, Finset.sum_sigma]
  simp only [map_sum, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · simp only [↓reduceIte, logValue]
    rw [← map_sum, MvPolynomial.support_sum_monomial_coeff]
  · intro m _ hm
    simp [Ne.symm hm]

/-- Use every nonzero symbolic log monomial, including repeated powers of
a patch variable. The low coefficients of the corrected series agree with 1. -/
theorem retained_correction_cancels (hZ : constantCoeff Z = 1)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) :
    X ^ h ∣ specialize Z z *
      (∏ a ∈ retainedTerms Z h, taylorFactor j (monomial a.1 (logValue Z z a))) - 1 := by
  have hs : constantCoeff (specialize Z z) = 1 := by
    rw [specialize, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hZ, map_one]
  refine correction_cancels hs hh hj (retainedTerms Z h)
    (fun a ↦ monomial a.1 (logValue Z z a)) ?_ (retained_log_dvd Z z h hZ)
  intro a ha
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial,
    ite_eq_right (retained_weight Z hZ ha).1.ne]

end Symbolic

end PEPSProofs.AmplitudeFinitePowers
