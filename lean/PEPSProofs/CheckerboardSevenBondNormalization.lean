import PEPSProofs.CheckerboardSevenBondMobius

/-! Normalization with all or none of the slots free. Keep one factor of 1/D
per slot when the Hermitian basis is summed on a shared bond. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
variable {D : ℕ} [NeZero D] {J : Type*} [Fintype J] [DecidableEq J]

omit [NeZero D] in
theorem match_sum (x y : Equiv.Perm J) :
    (∑ q : J → Pair D, spinMatch q x * spinMatch q y) = wickBondWeightSum D x y := by
  let E := Equiv.arrowProdEquivProdArrow J (fun _ ↦ Fin D) (fun _ ↦ Fin D)
  let f (p : (J → Fin D) × (J → Fin D)) :=
    wickMatchingWeight p.1 p.2 x * wickMatchingWeight p.1 p.2 y
  change (∑ q, f (E q)) = _
  rw [E.sum_comp, Fintype.sum_prod_type]
  rfl

theorem all_pairs (q t : J → Pair D) :
    (∑ i : J → Fin (D ^ 2), (∏ j, bondKernel (i j) (q j)) *
      ∏ j, bondKernel (i j) (t j).swap) =
      if t = q then ((D : ℂ) ^ Fintype.card J)⁻¹ else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j a ↦ bondKernel a (q j) * bondKernel a (t j).swap)]
  simp only [kernel_pair, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const,
    Finset.card_univ, inv_pow, funext_iff, mul_ite, mul_one, mul_zero]

theorem edgeSpin_sum (x y : Equiv.Perm J) :
    ∑ i : J → Fin (D ^ 2), edgeSpin i x y = (wickSpinEdgeWeight D x y : ℂ) := by
  rw [← wickBondWeightSum_eq_normalized_weight (NeZero.pos D), ← match_sum,
    Finset.sum_div]
  simp only [edgeSpin, leftSpin, rightSpin, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [mul_mul_mul_comm _ (spinMatch q x) _ _, ← Finset.sum_mul, all_pairs,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [div_eq_mul_inv, mul_comm]

theorem free_full_value (x y : WickEightSpin) :
    freePairs D x y Finset.univ = (wickSpinEdgeWeight D x y : ℂ) := by
  rw [free_full, edgeSpin_sum]

theorem kernel_zero (x : Pair D) :
    bondKernel 0 x = (D : ℂ)⁻¹ * wickDelta x.1 x.2 ∧ bondKernel 0 x.swap = bondKernel 0 x := by
  simp only [bondKernel, bondObservable_zero, Matrix.one_apply, wickDelta,
    Prod.fst_swap, Prod.snd_swap, eq_comm, and_self]

theorem left_zero (x : Equiv.Perm J) :
    leftSpin (D := D) 0 x = ((D : ℂ)⁻¹) ^ wickSpinLength x := by
  have he (q : J → Pair D) : (∏ j, bondKernel 0 (q j)) =
      ((D : ℂ) ^ Fintype.card J)⁻¹ * spinMatch q 1 := by
    simp only [(kernel_zero _).1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      inv_pow, spinMatch, wickMatchingWeight, Equiv.Perm.one_apply]
  simp only [leftSpin, Pi.zero_apply, he, mul_assoc, ← Finset.mul_sum, match_sum]
  rw [mul_comm, ← div_eq_mul_inv, wickBondWeightSum_eq_normalized_weight (NeZero.pos D)]
  simp only [wickSpinEdgeWeight, wickSpinDistance, inv_one, one_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem right_zero (x : Equiv.Perm J) :
    rightSpin (D := D) 0 x = ((D : ℂ)⁻¹) ^ wickSpinLength x := by
  rw [← left_zero]
  simp only [leftSpin, rightSpin, Pi.zero_apply, (kernel_zero _).2]

theorem free_empty_value (x y : WickEightSpin) :
    freePairs D x y ∅ = ((D : ℂ)⁻¹) ^ (wickSpinLength x + wickSpinLength y) := by
  rw [free_empty, edgeSpin, left_zero, right_zero, pow_add]

theorem trace_labels (i : J → Fin (D ^ 2)) :
    leftSpin i 1 = (if i = 0 then 1 else 0) ∧ rightSpin i 1 = (if i = 0 then 1 else 0) := by
  have he (j : J) :
      ∑ t : Pair D, bondKernel (i j) t * wickDelta t.1 t.2 =
        if i j = 0 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [wickDelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, kernel_trace]
  have hr (j : J) :
      ∑ t : Pair D, bondKernel (i j) t.swap * wickDelta t.1 t.2 =
        if i j = 0 then 1 else 0 := by
    rw [← he]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases t with ⟨a, b⟩
    by_cases h : b = a <;> simp [wickDelta, h]
  unfold leftSpin rightSpin spinMatch wickMatchingWeight
  simp only [Equiv.Perm.one_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (t : Pair D) ↦ bondKernel (i j) t * wickDelta t.1 t.2),
    ← Fintype.prod_sum (fun j (t : Pair D) ↦ bondKernel (i j) t.swap * wickDelta t.1 t.2)]
  simp only [he, hr, Fintype.prod_boole, funext_iff, Pi.zero_apply, and_self]

theorem boundary_sector (x y : WickEightSpin) (hb : x = 1 ∨ y = 1) (p : Pattern) :
    sector D x y p = if ∅ = p then freePairs D x y ∅ else 0 := by
  have hz (b : Block (D ^ 2)) (hn : b ≠ 0) : edgeSpin (packed b) x y = 0 := by
    have he : packed b ≠ 0 := fun h ↦
      hn ((packed_bijective _).injective (h.trans packed_zero.symm))
    unfold edgeSpin
    rcases hb with rfl | rfl
    · rw [(trace_labels _).1, ite_eq_right he, zero_mul]
    rw [(trace_labels _).2, ite_eq_right he, mul_zero]
  rw [sector, Finset.sum_eq_single 0, packed_zero, (flags_empty 0).mpr rfl, free_empty]
  · intro b _ hn
    rw [hz b hn, ite_self]
  simp

theorem kernel_boundary (x y : WickEightSpin) (hb : x = 1 ∨ y = 1) :
    kernel D x y = ((D : ℝ)⁻¹) ^ (wickSpinLength x + wickSpinLength y) := by
  have he := boundary_sector (D := D) x y hb
  unfold kernel
  rw [Finset.sum_eq_single ∅]
  · rw [he, ite_eq_left rfl, free_empty_value, norm_pow, norm_inv, Complex.norm_natCast]
  · intro p _ hp
    rw [he, ite_eq_right (Ne.symm hp), norm_zero]
  simp

end PEPSProofs.ReadoutBorn.CheckerboardSeven
