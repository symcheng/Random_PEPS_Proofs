import PEPSProofs.LowCornerHaar

/-! Local comparison of density purity weighted by a signal, at the
low-dimensional pairs in fd:thm:lowcorner. The coefficient families
for the two operators may have different spectator labels. -/

open Matrix TensorPower MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate
noncomputable section

namespace PEPSProofs.LowCorner

variable {I : Type*} [Fintype I] [DecidableEq I] {D p : ℕ}

/-- Subtract the local scalar part before rotating a selected leg. -/
def center (A : Operator I) : Operator I :=
  A - (A.trace / (Fintype.card I : ℂ)) • 1

theorem center_trace (hm : 0 < Fintype.card I) (A : Operator I) :
    (center A).trace = 0 := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [center, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    div_mul_cancel₀ _ hn, sub_self]

theorem center_hermitian {A : Operator I} (ha : A.IsHermitian) :
    (center A).IsHermitian := by
  have htr : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose, ha.eq]
  rw [Matrix.IsHermitian, center, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, ha.eq, star_div₀, htr, star_natCast]

theorem center_sq (hm : 0 < Fintype.card I) (A : Operator I) (ha : A.IsHermitian) :
    ‖center A‖ ^ 2 = ‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / Fintype.card I := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : conj A.trace = A.trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, ha.eq]
  apply Complex.ofReal_injective
  rw [← trace_sq_hermitian (center_hermitian ha), Complex.ofReal_sub,
    ← trace_sq_hermitian ha, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', ht]
  simp only [center, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  field_simp
  ring

theorem compress_trace (A : Operator (Leg D p)) (U : Rotation D p) :
    (compress A U).trace = A.trace := by
  rw [compress, Matrix.trace_partialTraceRight, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show (U : Operator (Leg D p)) * (star U : Operator (Leg D p)) = 1 from U.property.2,
    Matrix.one_mul]

theorem compress_center (h : Pair D p) (A : Operator (Leg D p)) (U : Rotation D p) :
    compress (center A) U = center (compress A U) := by
  have hp : (p : ℂ) ≠ 0 := by
    have h' := h.bounds.2.2.1
    exact_mod_cast (by omega : p ≠ 0)
  have hs (B C : Operator (Leg D p)) :
      Matrix.partialTraceRight (B - C) =
        Matrix.partialTraceRight B - Matrix.partialTraceRight C :=
    map_sub (Matrix.partialTraceRightLM (α := Fin D) (β := Fin p)) B C
  rw [center, center, compress_trace]
  simp only [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, show (star U : Operator (Leg D p)) * (U : Operator (Leg D p)) = 1 from U.property.1,
    hs, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_smul]
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hp]

theorem compress_sq (h : Pair D p) (A : Operator (Leg D p)) (ha : A.IsHermitian)
    (U : Rotation D p) :
    ‖compress A U‖ ^ 2 = ‖A.trace‖ ^ 2 / D + ‖compress (center A) U‖ ^ 2 := by
  have hd : 0 < Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    have := h.bounds.1
    omega
  rw [compress_center h, center_sq hd _ (compress_hermitian ha U), compress_trace,
    Fintype.card_fin]
  ring

theorem card_leg_pos (h : Pair D p) : 0 < Fintype.card (Leg D p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  exact lt_of_lt_of_le (by decide : 0 < 6) h.bounds.2.2.2

/-- Whole-state and marginal weights in the one-site recursion. -/
def whole (D p : ℕ) (b : Bool) : ℝ := if b then beta D else fOne D p

def marginal (D p : ℕ) (b : Bool) : ℝ :=
  1 / D - whole D p b / (D * p : ℝ)

theorem price_split (h : Pair D p) (b : Bool) :
    0 ≤ marginal D p b ∧ 0 ≤ whole D p b ∧
    marginal D p b + whole D p b = (alpha D b : ℝ) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases b <;> norm_num [marginal, whole, alpha, beta, fOne]

theorem local_cross (h : Pair D p) (A X : Operator (Leg D p))
    (ha : A.IsHermitian) (hz : A.trace = 0) (hx : X.IsHermitian) (ht : X.trace = 0) :
    (∫ U, ‖compress A U‖ ^ 2 * ‖compress X U‖ ^ 2 ∂unitaryHaar (Leg D p)) ≤
      (beta D * fOne D p) * (‖A‖ ^ 2 * ‖X‖ ^ 2) := by
  let F (B : Operator (Leg D p)) (U : Rotation D p) := ‖compress B U‖ ^ 2
  have hi (B : Operator (Leg D p)) : MemLp (F B) (ENNReal.ofReal 2) (unitaryHaar (Leg D p)) :=
    ((compress_continuous B).norm.pow 2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (f := F A) (g := F X)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hi A) (hi X)
  simp only [F, Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul] at hc
  refine hc.trans ?_
  have hh : 0 ≤ beta D * fOne D p :=
    mul_nonneg (price_split h true).2.1 (price_split h false).2.1
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
  refine (Real.sqrt_le_sqrt (mul_le_mul (local_fourth_le h A ha hz)
    (local_fourth_le h X hx ht) (integral_nonneg fun _ ↦ by positivity) (by positivity))).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh,
    ← mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), mul_pow]

theorem compress_integrable (A : Operator (Leg D p)) :
    Integrable (fun U ↦ ‖compress A U‖ ^ 2) (unitaryHaar (Leg D p)) := by
  exact ((compress_continuous A).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem compress_product_integrable (A X : Operator (Leg D p)) :
    Integrable (fun U ↦ ‖compress A U‖ ^ 2 * ‖compress X U‖ ^ 2) (unitaryHaar (Leg D p)) := by
  exact (((compress_continuous A).norm.pow 2).mul ((compress_continuous X).norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem selected_pair (h : Pair D p) (A X : Operator (Leg D p))
    (ha : A.IsHermitian) (hx : X.IsHermitian) (hz : X.trace = 0) :
    (∫ U, ‖compress A U‖ ^ 2 * ‖compress X U‖ ^ 2 ∂unitaryHaar (Leg D p)) ≤
      fOne D p * ‖X‖ ^ 2 *
        (marginal D p true * ‖A.trace‖ ^ 2 + whole D p true * ‖A‖ ^ 2) := by
  have hm := card_leg_pos h
  have hc := local_cross h (center A) X (center_hermitian ha) (center_trace hm A) hx hz
  simp_rw [compress_sq h A ha, add_mul]
  rw [integral_add ((compress_integrable X).const_mul _) (compress_product_integrable _ _),
    integral_const_mul, local_second h X hx hz]
  refine (add_le_add_right hc _).trans_eq ?_
  rw [center_sq hm A ha, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  simp only [marginal, whole, ↓reduceIte]
  ring

theorem unselected_pair (h : Pair D p) (A : Operator (Leg D p)) (ha : A.IsHermitian) :
    (∫ U, ‖compress A U‖ ^ 2 ∂unitaryHaar (Leg D p)) =
      marginal D p false * ‖A.trace‖ ^ 2 + whole D p false * ‖A‖ ^ 2 := by
  have hm := card_leg_pos h
  simp_rw [compress_sq h A ha]
  rw [integral_add (integrable_const _) (compress_integrable _),
    integral_const, probReal_univ, one_smul,
    local_second h (center A) (center_hermitian ha) (center_trace hm A),
    center_sq hm A ha, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  simp [marginal, whole]
  ring

variable {S T : Type*} [Fintype S] [Fintype T]

def familyOutput (A : S → Operator (Leg D p)) (U : Rotation D p) : ℝ :=
  ∑ s, ‖compress (A s) U‖ ^ 2

def familyMass (A : S → Operator (Leg D p)) : ℝ := ∑ s, ‖A s‖ ^ 2

def familyMarginal (A : S → Operator (Leg D p)) : ℝ := ∑ s, ‖(A s).trace‖ ^ 2

theorem family_continuous (A : S → Operator (Leg D p)) :
    Continuous (familyOutput A) := by
  exact continuous_finsetSum _ fun s _ ↦ (compress_continuous (A s)).norm.pow 2

theorem family_second (h : Pair D p) (X : T → Operator (Leg D p))
    (hx : ∀ t, (X t).IsHermitian) (hz : ∀ t, (X t).trace = 0) :
    (∫ U, familyOutput X U ∂unitaryHaar (Leg D p)) = fOne D p * familyMass X := by
  unfold familyOutput familyMass
  rw [integral_finsetSum _ (fun t _ ↦ compress_integrable (X t)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ local_second h _ (hx t) (hz t)

/-- A traced signal is independent of the fresh rotation. The remaining
two-copy identity takes the same form as the selected bound. -/
theorem weighted_unselected (h : Pair D p) (A : S → Operator (Leg D p))
    (ha : ∀ s, (A s).IsHermitian) (x : ℝ) :
    (∫ U, familyOutput A U * x ∂unitaryHaar (Leg D p)) =
      (marginal D p false * familyMarginal A + whole D p false * familyMass A) * x := by
  unfold familyOutput familyMarginal familyMass
  rw [integral_mul_const, integral_finsetSum _ (fun s _ ↦ compress_integrable (A s)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg (· * x) (Finset.sum_congr rfl fun s _ ↦ unselected_pair h _ (ha s))

/-- One shared rotation. The spectator labels of the density and of
the selected signal are independent finite index types. -/
theorem weighted_selected (h : Pair D p)
    (A : S → Operator (Leg D p)) (X : T → Operator (Leg D p))
    (ha : ∀ s, (A s).IsHermitian) (hx : ∀ t, (X t).IsHermitian)
    (hz : ∀ t, (X t).trace = 0) :
    (∫ U, familyOutput A U * familyOutput X U ∂unitaryHaar (Leg D p)) ≤
      (marginal D p true * familyMarginal A + whole D p true * familyMass A) *
        (∫ U, familyOutput X U ∂unitaryHaar (Leg D p)) := by
  rw [family_second h X hx hz]
  unfold familyOutput familyMarginal familyMass
  simp_rw [Fintype.sum_mul_sum]
  rw [integral_finsetSum _ (fun s _ ↦ integrable_finsetSum _ fun t _ ↦
    compress_product_integrable (A s) (X t)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum, Fintype.sum_mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [integral_finsetSum _ (fun t _ ↦ compress_product_integrable (A s) (X t))]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [mul_comm _ (fOne D p * ‖X t‖ ^ 2)]
  exact selected_pair h _ _ (ha s) (hx t) (hz t)

end PEPSProofs.LowCorner
