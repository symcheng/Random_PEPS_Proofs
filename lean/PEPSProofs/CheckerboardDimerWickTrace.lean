import PEPSProofs.CheckerboardDimerWickRecursion
import PEPSProofs.CheckerboardSevenGiftDimerAverageGrouping

/-! Connect the unscaled split-and-join formula to the rational
normalized Wishart tables in the dimer angular prices. -/

open MeasureTheory QICLean.ComplexGaussian Finset

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

variable {D b : ℕ}

private theorem wickTraces_scale (z : ℂ) (W : Matrix (Fin D) (Fin D) ℂ) (rs : List ℕ) :
    wickTraces (z • W) rs = z ^ rs.sum * wickTraces W rs := by
  induction rs with
  | nil => simp [wickTraces]
  | cons r rs ih =>
    change ((z • W) ^ r).trace * wickTraces (z • W) rs =
      z ^ (r + rs.sum) * ((W ^ r).trace * wickTraces W rs)
    rw [ih, smul_pow, Matrix.trace_smul, smul_eq_mul, pow_add]
    ring

private theorem wickTraces_real (W : Matrix (Fin D) (Fin D) ℂ) (hW : W.IsHermitian)
    (rs : List ℕ) : wickTraces W rs = (dimerTraceProduct rs W : ℂ) := by
  have h (k : ℕ) : (W ^ k).trace = ((W ^ k).trace.re : ℂ) := by
    rw [hW.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    change (hW.eigenvalues i : ℂ) ^ k = (((hW.eigenvalues i : ℂ) ^ k).re : ℂ)
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  induction rs with
  | nil => simp [wickTraces, dimerTraceProduct]
  | cons r rs ih =>
    change (W ^ r).trace * wickTraces W rs =
      (((W ^ r).trace.re * dimerTraceProduct rs W : ℝ) : ℂ)
    rw [Complex.ofReal_mul, ih, ← h]

private theorem dimerOrdered_eq (W : Matrix (Fin D) (Fin D) ℂ) (hW : W.IsHermitian)
    (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r) :
    dimerTraceProduct rs W = wishartPermutationTrace (dimerOrderedCyclePermutation rs) W := by
  rw [wishartPermutationTrace_eq_cycle_prod _ W hW]
  exact (orderedCyclePermutation_prod_cycles rs hp (fun j ↦ (W ^ j).trace.re)).symm

private theorem wick_radial (hb : 0 < b) (hD : 0 < D) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    (b : ℂ) ^ k *
      ((∫ x : Sample (Fin b × Fin D), wishartPermutationTrace σ (gaussianProbeMatrix x)
        ∂law (Fin b × Fin D) : ℝ) : ℂ) =
    ((b * D).ascFactorial k : ℂ) *
      ((∫ x : Sample (Fin b × Fin D), wishartPermutationTrace σ (normalizedGaussianWishart x)
        ∂law (Fin b × Fin D) : ℝ) : ℂ) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hC : ((b * D).ascFactorial k : ℂ) ≠ 0 := by
    have h := Nat.ascFactorial_pos (b * D - 1) k
    rw [Nat.sub_add_cancel (Nat.mul_pos hb hD)] at h
    exact_mod_cast h.ne'
  rw [(wishartPermutationTrace_raw_integral σ).2, wishartPermutationTrace_integral hb hD σ]
  rw [← Complex.ofReal_natCast b, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div]
  push_cast
  field_simp
  rw [← mul_pow, one_div, mul_inv_cancel₀ hb', one_pow, one_mul]

open scoped ComplexOrder MatrixOrder in
/-- The radial factor removed by the original angular law is exactly
the rising factorial, without a remaining power of the column count. -/
theorem wickMoment_eq_table (hD : 0 < D) (hDb : D ≤ b) (rs : List ℕ)
    (hp : ∀ r ∈ rs, 0 < r) :
    wickMoment D b rs =
      ((b * D).ascFactorial rs.sum : ℂ) * (dimerWishartTraceTable D b rs : ℂ) := by
  have hb := lt_of_lt_of_le hD hDb
  have h (x : Sample (Fin b × Fin D)) :
      wickTraces (wickGram x) rs = (b : ℂ) ^ rs.sum *
        (wishartPermutationTrace (dimerOrderedCyclePermutation rs) (gaussianProbeMatrix x) : ℂ) := by
    have hh := (gaussianProbeMatrix_posSemidef x).isHermitian
    rw [wickGram_eq hb, wickTraces_scale, wickTraces_real _ hh, dimerOrdered_eq _ hh rs hp]
  unfold wickMoment
  simp_rw [h]
  rw [integral_const_mul, integral_complex_ofReal, wick_radial hb hD]
  have hEq (x : Sample (Fin b × Fin D)) :=
    dimerOrdered_eq _ (normalizedGaussianWishart_posSemidef x).isHermitian rs hp
  simp_rw [← hEq]
  rw [(dimerWishartTraceTable_eq_ordered_integral hD hDb rs hp).2]
  norm_cast

/-- Each pair gives a multiplicity and a list of lower trace powers.
The selected incoming power is k+2. -/
def wickChildren (D b k : ℕ) (rs : List ℕ) : List (ℕ × List ℕ) :=
  (b + D, (k + 1) :: rs) ::
    ((List.range k).map (fun t ↦ (1, (t + 1) :: (k - t) :: rs))) ++ wickJoins (k + 1) rs

theorem wickMoment_children (D b k : ℕ) (rs : List ℕ) :
    wickMoment D b ((k + 2) :: rs) =
      ((wickChildren D b k rs).map fun p ↦ (p.1 : ℂ) * wickMoment D b p.2).sum := by
  rw [wickMoment_step]
  simp only [wickChildren, List.cons_append, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.sum_cons, List.sum_append, Nat.cast_add, Nat.cast_one, one_mul,
    add_assoc, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

private theorem wickJoins_valid (k : ℕ) (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r)
    (p : ℕ × List ℕ) (hm : p ∈ wickJoins k rs) :
    p.2.sum = k + rs.sum ∧ ∀ r ∈ p.2, 0 < r := by
  induction rs generalizing p with
  | nil => simp [wickJoins] at hm
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.forall_mem_cons.mp hp
    rw [wickJoins, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [List.sum_cons, List.forall_mem_cons]
      exact ⟨add_assoc .., by omega, ht⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨he, hpos⟩ := ih ht q hq
    simp only [List.sum_cons, List.forall_mem_cons, he]
    exact ⟨by omega, hr, hpos⟩

theorem wickChildren_valid (D b k : ℕ) (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r)
    (p : ℕ × List ℕ) (hm : p ∈ wickChildren D b k rs) :
    p.2.sum = k + 1 + rs.sum ∧ ∀ r ∈ p.2, 0 < r := by
  simp only [wickChildren, List.cons_append, List.mem_cons, List.mem_append] at hm
  rcases hm with rfl | hm | hm
  · simpa using hp
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    simp only [List.mem_range] at ht
    simp only [List.sum_cons, List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, hp⟩
  · exact wickJoins_valid _ _ hp p hm

private theorem wickMoment_children_eq_table (hD : 0 < D) (hDb : D ≤ b) (k : ℕ)
    (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r) :
    wickMoment D b ((k + 2) :: rs) =
      ((b * D).ascFactorial (k + 1 + rs.sum) : ℂ) *
        ((((wickChildren D b k rs).map fun p ↦
          (p.1 : ℚ) * dimerWishartTraceTable D b p.2).sum : ℚ) : ℂ) := by
  rw [wickMoment_children]
  push_cast
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  simp only [List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_natCast]
  apply List.map_congr_left
  intro p hm
  obtain ⟨he, hpos⟩ := wickChildren_valid D b k rs hp p hm
  rw [wickMoment_eq_table hD hDb _ hpos, he]
  ring

/-- A rational recurrence for the same table used in the original
Gaussian moment proof. Each child has degree one less. -/
theorem dimerWishartTraceTable_step (hD : 0 < D) (hDb : D ≤ b) (k : ℕ)
    (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r) :
    ((b * D + (k + 1 + rs.sum) : ℕ) : ℚ) * dimerWishartTraceTable D b ((k + 2) :: rs) =
      ((wickChildren D b k rs).map fun p ↦ (p.1 : ℚ) * dimerWishartTraceTable D b p.2).sum := by
  have he := wickMoment_children_eq_table hD hDb k rs hp
  have hp' : ∀ r ∈ (k + 2) :: rs, 0 < r := List.forall_mem_cons.mpr ⟨by omega, hp⟩
  rw [wickMoment_eq_table hD hDb _ hp', List.sum_cons,
    show k + 2 + rs.sum = k + 1 + rs.sum + 1 by omega, Nat.ascFactorial_succ,
    Nat.cast_mul, mul_comm _ ((b * D).ascFactorial _ : ℂ), mul_assoc] at he
  have hC : ((b * D).ascFactorial (k + 1 + rs.sum) : ℂ) ≠ 0 := by
    have h := Nat.ascFactorial_pos (b * D - 1) (k + 1 + rs.sum)
    rw [Nat.sub_add_cancel (Nat.mul_pos (hD.trans_le hDb) hD)] at h
    exact_mod_cast h.ne'
  apply (Rat.cast_injective (α := ℂ))
  rw [Rat.cast_mul, Rat.cast_natCast]
  exact mul_left_cancel₀ hC he

end PEPSProofs.ReadoutBorn
