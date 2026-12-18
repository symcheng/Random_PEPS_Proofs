import QICLean.Analysis.TraceDistance
import QICLean.Analysis.RectangularTraceNormTruncation
import Mathlib.Algebra.BigOperators.Fin

/-! Orthogonal identity and traceless sectors at arbitrary bond dimension. -/

open scoped Matrix Kronecker Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierMatrixSectors

noncomputable section

variable {α : Type*} [Fintype α] {D : ℕ}

private def normalizedIdentity (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (1 / (D : ℂ) : ℂ) • 1

/-- The component of a two-register operator which is constant on the
right identity direction. -/
def rightIdentityPart (A : Matrix (α × Fin D) (α × Fin D) ℂ) :
    Matrix (α × Fin D) (α × Fin D) ℂ :=
  Matrix.partialTraceRight A ⊗ₖ normalizedIdentity D

/-- The component orthogonal to the right identity direction. -/
def rightTracelessPart (A : Matrix (α × Fin D) (α × Fin D) ℂ) :
    Matrix (α × Fin D) (α × Fin D) ℂ :=
  A - rightIdentityPart A

omit [Fintype α] in
theorem partialTraceRight_rightTracelessPart [NeZero D] (A : Matrix (α × Fin D) (α × Fin D) ℂ) :
    Matrix.partialTraceRight (rightTracelessPart A) = 0 := by
  have hid : (normalizedIdentity D).trace = 1 := by
    simp only [normalizedIdentity, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne D))
  change Matrix.partialTraceRightLM (A - rightIdentityPart A) = 0
  rw [map_sub]
  change Matrix.partialTraceRight A - Matrix.partialTraceRight (rightIdentityPart A) = 0
  rw [rightIdentityPart, Matrix.partialTraceRight_kronecker, hid, one_smul, sub_self]

private theorem trace_orthogonal_right [NeZero D] (A : Matrix (α × Fin D) (α × Fin D) ℂ) :
    ((rightTracelessPart A)ᴴ * rightIdentityPart A).trace = 0 := by
  have htr : Matrix.partialTraceRight (rightTracelessPart A)ᴴ = 0 := by
    have hc : Matrix.partialTraceRight (rightTracelessPart A)ᴴ =
        (Matrix.partialTraceRight (rightTracelessPart A))ᴴ := by
      ext i j
      simp only [Matrix.partialTraceRight_apply, Matrix.conjTranspose_apply, star_sum]
    rw [hc, partialTraceRight_rightTracelessPart, Matrix.conjTranspose_zero]
  rw [rightIdentityPart, normalizedIdentity, Matrix.kronecker_smul, Matrix.mul_smul,
    Matrix.trace_smul, ← Matrix.trace_partialTraceRight_mul, htr, zero_mul,
    Matrix.trace_zero, smul_zero]

private theorem normalizedIdentity_frobenius_sq [NeZero D] :
    ((normalizedIdentity D)ᴴ * normalizedIdentity D).trace.re = 1 / (D : ℝ) := by
  have hi : (normalizedIdentity D)ᴴ = normalizedIdentity D := by
    simp [normalizedIdentity, Matrix.conjTranspose_smul]
  rw [hi, normalizedIdentity, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  rw [show (1 / (D : ℂ)) * (1 / (D : ℂ)) * (D : ℂ) = 1 / (D : ℂ) by field_simp,
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

/-- One orthogonal split, with the exact factor on the smaller marginal. -/
theorem frobenius_sq_split_right [NeZero D] (A : Matrix (α × Fin D) (α × Fin D) ℂ) :
    ‖A‖ ^ 2 = ‖rightTracelessPart A‖ ^ 2 + (1 / (D : ℝ) : ℝ) * ‖Matrix.partialTraceRight A‖ ^ 2 := by
  let B := rightIdentityPart A
  let C := rightTracelessPart A
  have hsum : C + B = A := sub_add_cancel _ _
  have hCB : (Cᴴ * B).trace = 0 := trace_orthogonal_right A
  have hBC : (Bᴴ * C).trace = 0 := by
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] using congrArg star hCB
  have hsplit : ‖A‖ ^ 2 = ‖C‖ ^ 2 + ‖B‖ ^ 2 := by
    nth_rewrite 1 [← hsum]
    simp only [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
      Matrix.conjTranspose_add, add_mul, mul_add, Matrix.trace_add, hCB, hBC,
      add_zero, zero_add, Complex.add_re]
  have hnB : ‖B‖ ^ 2 = (1 / (D : ℝ) : ℝ) * ‖Matrix.partialTraceRight A‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq B]
    change ((Matrix.partialTraceRight A ⊗ₖ normalizedIdentity D)ᴴ *
      (Matrix.partialTraceRight A ⊗ₖ normalizedIdentity D)).trace.re = _
    rw [Matrix.trace_conjTranspose_mul_self_re_kronecker, normalizedIdentity_frobenius_sq,
      Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, mul_comm]
  rw [hsplit, hnB]

/-- An ordered register of virtual legs, each of dimension `D`. -/
def Register (D : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Register D n × Fin D

instance registerFintype (D n : ℕ) : Fintype (Register D n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Register D n × Fin D))

private def splitIndex (n : ℕ) (α : Type*) : ((α × Register D n) × Fin D) ≃
    α × Register D (n + 1) :=
  Equiv.prodAssoc _ _ _

private def keepIndex (n : ℕ) (α : Type*) : ((α × Fin D) × Register D n) ≃
    (α × Register D n) × Fin D :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl α).prodCongr (Equiv.prodComm (Fin D) (Register D n))).trans
      (Equiv.prodAssoc _ _ _).symm)

private def sectorSquaredWithFactor (dropFactor : ℝ) : (n : ℕ) → (α : Type u) → [Fintype α] →
    Matrix (α × Register D n) (α × Register D n) ℂ → (Fin n → Bool) → ℝ
  | 0, _, _, A, _ => ‖A‖ ^ 2
  | n + 1, α, _, A, choose =>
    let split := A.submatrix (splitIndex n α) (splitIndex n α)
    if choose 0 then
      sectorSquaredWithFactor dropFactor n (α × Fin D)
        ((rightTracelessPart split).submatrix (keepIndex n α) (keepIndex n α)) (Fin.tail choose)
    else
      dropFactor * sectorSquaredWithFactor dropFactor n α (Matrix.partialTraceRight split) (Fin.tail choose)

/-- Squared sector weight for a fixed choice of traceless (`true`) or
identity (`false`) on each leg. A kept leg moves to the spectator register;
an omitted leg is traced out and contributes weight `1/D`. -/
def sectorSquared (n : ℕ) (α : Type u) [Fintype α] (A : Matrix (α × Register D n) (α × Register D n) ℂ)
    (choose : Fin n → Bool) : ℝ :=
  sectorSquaredWithFactor (1 / (D : ℝ)) n α A choose

/-- Squared sector norm after taking the ordinary marginal on omitted legs. -/
def projectedMarginalSquared (n : ℕ) (α : Type u) [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (choose : Fin n → Bool) : ℝ :=
  sectorSquaredWithFactor 1 n α A choose

def omittedCount {n : ℕ} (choose : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ choose j = false).card

private theorem omittedCount_succ {n : ℕ} (choose : Fin (n + 1) → Bool) :
    omittedCount choose = (if choose 0 then 0 else 1) + omittedCount (Fin.tail choose) := by
  have hcount {m : ℕ} (f : Fin m → Bool) :
      omittedCount f = ∑ i, (if f i = false then 1 else 0 : ℕ) := by
    simp [omittedCount]
  rw [hcount choose, Fin.sum_univ_succ, hcount (Fin.tail choose)]
  have hhead : (if choose 0 = false then (1 : ℕ) else 0) = if choose 0 then 0 else 1 := by
    cases h : choose 0 <;> simp
  rw [hhead]
  rfl

private theorem sectorSquaredWithFactor_eq_mul (q : ℝ) (n : ℕ) {α : Type u} [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (choose : Fin n → Bool) :
    sectorSquaredWithFactor q n α A choose =
      q ^ omittedCount choose * sectorSquaredWithFactor 1 n α A choose := by
  induction n generalizing α with
  | zero => simp [sectorSquaredWithFactor, omittedCount]
  | succ n ih =>
    rw [omittedCount_succ choose]
    cases h : choose 0
    · simp only [sectorSquaredWithFactor, h, Bool.false_eq_true, ite_false, ih, one_mul, pow_add, pow_one]
      ring
    · simp only [sectorSquaredWithFactor, h, ite_true, zero_add]
      exact ih _ _

/-- The precise (D^{-|\mathrm{omitted}|}) factor multiplying the projected
norm of each marginal. -/
theorem sectorSquared_eq_projMarginal (n : ℕ) {α : Type u} [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (choose : Fin n → Bool) :
    sectorSquared n α A choose =
      (1 / (D : ℝ) : ℝ) ^ omittedCount choose * projectedMarginalSquared n α A choose :=
  sectorSquaredWithFactor_eq_mul _ n A choose

/-- The squared Hilbert--Schmidt norm is the sum over the mutually orthogonal
identity and traceless sector weights. This holds in particular for four
legs with any fixed spectator register. -/
theorem sum_sectorSquared_eq [NeZero D] (n : ℕ) {α : Type u} [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) :
    (∑ choose : Fin n → Bool, sectorSquared n α A choose) = ‖A‖ ^ 2 := by
  induction n generalizing α with
  | zero => simp [sectorSquared, sectorSquaredWithFactor]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp
      (fun choose ↦ sectorSquared (n + 1) α A choose)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv_apply,
      sectorSquaredWithFactor, sectorSquared,
      Fin.cons_zero, Fin.tail_cons, ite_true, ite_false, Bool.false_eq_true,
      ← Finset.mul_sum]
    let B := A.submatrix (splitIndex n α) (splitIndex n α)
    change (∑ choose, sectorSquared n (α × Fin D)
      ((rightTracelessPart B).submatrix (keepIndex n α) (keepIndex n α)) choose) +
        (1 / (D : ℝ) : ℝ) * (∑ choose, sectorSquared n α (Matrix.partialTraceRight B) choose) =
      ‖A‖ ^ 2
    rw [ih, ih, Matrix.frobenius_norm_submatrix_equiv]
    have h := frobenius_sq_split_right B
    rw [Matrix.frobenius_norm_submatrix_equiv] at h
    exact h.symm

/-- With no spectator degrees of freedom, the all-identity sector is the
square of the total trace, scaled by `D⁻ⁿ`. -/
theorem all_identity_sectorSquared (n : ℕ) {α : Type u} [Fintype α] [Unique α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) :
    sectorSquared n α A (fun _ ↦ false) = (1 / (D : ℝ) : ℝ) ^ n * ‖A.trace‖ ^ 2 := by
  induction n with
  | zero =>
    let _ : Unique (α × Register D 0) :=
      { default := (default, ())
        uniq := fun i ↦ Prod.ext (Subsingleton.elim _ _) (by cases i.2; rfl) }
    simp only [sectorSquared, sectorSquaredWithFactor, pow_zero, one_mul, Matrix.trace, Matrix.diag,
      Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_unique]
  | succ n ih =>
    let split := A.submatrix (splitIndex n α) (splitIndex n α)
    have hsplit : (Matrix.partialTraceRight split).trace = A.trace := by
      rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv]
    change (1 / (D : ℝ) : ℝ) * sectorSquared n α (Matrix.partialTraceRight split) (fun _ ↦ false) = _
    rw [ih, hsplit, pow_succ]
    ring

/-- A trace-zero difference has no all-identity component. -/
theorem sum_nonempty_sectorSquared_eq [NeZero D] (n : ℕ) {α : Type u} [Fintype α] [Unique α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (htrace : A.trace = 0) :
    (∑ choose ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ ↦ false),
      sectorSquared n α A choose) = ‖A‖ ^ 2 := by
  classical
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n → Bool))
    (sectorSquared n α A) (Finset.mem_univ (fun _ ↦ false))
  rw [all_identity_sectorSquared n A, htrace, sum_sectorSquared_eq] at h
  simpa using h

theorem register_card (D n : ℕ) : Fintype.card (Register D n) = D ^ n := by
  induction n with
  | zero => change Fintype.card Unit = D ^ 0; simp
  | succ n ih =>
    change Fintype.card (Register D n × Fin D) = D ^ (n + 1)
    simp [Fintype.card_prod, ih, pow_succ]

end

end PEPSProofs.FrontierMatrixSectors
