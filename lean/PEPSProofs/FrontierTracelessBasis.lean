import PEPSProofs.FrontierHaar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

/-! Hilbert–Schmidt coordinates of one frontier leg at arbitrary bond dimension. -/

open Matrix WithLp
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierTracelessBasis

abbrev Upper (D : ℕ) := {p : Fin D × Fin D // p.1 < p.2}

abbrev Direction (D : ℕ) := Fin (D - 1) ⊕ (Upper D × Bool)

private def diagonalPivot {D : ℕ} (i : Fin (D - 1)) : Fin D :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private def diagonalValue {D : ℕ} (i : Fin (D - 1)) (r : Fin D) : ℂ :=
  if r < diagonalPivot i then 1 else
    if r = diagonalPivot i then -((diagonalPivot i).val : ℂ) else 0

private theorem sum_indicator_below {D : ℕ} (k : Fin D) :
    (∑ r : Fin D, if r < k then (1 : ℂ) else 0) = k.val := by
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun r : Fin D => r < k) = Finset.Iio k := by
    ext r
    simp
  rw [hs]
  simp [Fin.card_Iio]

private theorem diagonalValue_eq_sub {D : ℕ} (i : Fin (D - 1)) (r : Fin D) :
    diagonalValue i r = (if r < diagonalPivot i then 1 else 0) -
      (if r = diagonalPivot i then ((diagonalPivot i).val : ℂ) else 0) := by
  unfold diagonalValue
  split
  · rename_i h
    simp [ne_of_lt h]
  · by_cases h : r = diagonalPivot i <;> simp [h]

private theorem sum_diagonalValue {D : ℕ} (i : Fin (D - 1)) :
    (∑ r : Fin D, diagonalValue i r) = 0 := by
  simp_rw [diagonalValue_eq_sub]
  rw [Finset.sum_sub_distrib, sum_indicator_below]
  simp

private theorem diagonalValue_mul_of_lt {D : ℕ} {i j : Fin (D - 1)} (hij : i < j) (r : Fin D) :
    diagonalValue i r * diagonalValue j r = diagonalValue i r := by
  have hp : diagonalPivot i < diagonalPivot j := by
    change i.val + 1 < j.val + 1
    exact Nat.succ_lt_succ hij
  by_cases hr : r ≤ diagonalPivot i
  · have hj : diagonalValue j r = 1 := ite_eq_left (hr.trans_lt hp)
    rw [hj, mul_one]
  · have hi : ¬ r < diagonalPivot i := fun h => hr h.le
    have he : r ≠ diagonalPivot i := fun h => hr h.le
    simp [diagonalValue, hi, he]

private theorem sum_diagonalValue_sq {D : ℕ} (i : Fin (D - 1)) :
    (∑ r : Fin D, diagonalValue i r * diagonalValue i r) =
      ((i.val + 1 : ℕ) * (i.val + 2 : ℕ) : ℂ) := by
  have hpoint (r : Fin D) : diagonalValue i r * diagonalValue i r =
      (if r < diagonalPivot i then 1 else 0) +
        (if r = diagonalPivot i then ((diagonalPivot i).val : ℂ) ^ 2 else 0) := by
    unfold diagonalValue
    split
    · rename_i h
      simp [ne_of_lt h]
    · by_cases h : r = diagonalPivot i <;> simp [h, pow_two]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, sum_indicator_below]
  simp [diagonalPivot]; ring

private def upperValue (b : Bool) : ℂ := if b then Complex.I else 1

private def raw {D : ℕ} : Direction D → Matrix (Fin D) (Fin D) ℂ
  | .inl i => Matrix.diagonal (diagonalValue i)
  | .inr (p, b) => Matrix.single p.1.1 p.1.2 (upperValue b) +
      Matrix.single p.1.2 p.1.1 (conj (upperValue b))

private def rawWeight {D : ℕ} : Direction D → ℝ
  | .inl i => (i.val + 1 : ℕ) * (i.val + 2 : ℕ)
  | .inr _ => 2

private theorem rawWeight_pos {D : ℕ} (a : Direction D) : 0 < rawWeight a := by
  rcases a with i | q
  · simp [rawWeight, Nat.cast_add]; positivity
  · norm_num [rawWeight]

private theorem raw_trace {D : ℕ} (a : Direction D) : (raw a).trace = 0 := by
  rcases a with i | ⟨p, b⟩
  · simpa only [raw, Matrix.trace_diagonal] using sum_diagonalValue i
  · have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [raw, hne, hne.symm]

private theorem raw_hermitian {D : ℕ} (a : Direction D) : (raw a).IsHermitian := by
  rcases a with i | ⟨p, b⟩
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext r
    change conj (diagonalValue i r) = diagonalValue i r
    unfold diagonalValue
    split_ifs <;> simp
  · change (raw (.inr (p, b)))ᴴ = raw (.inr (p, b))
    simp [raw, add_comm]

private theorem raw_pair_trace {D : ℕ} (a b : Direction D) :
    (raw a * raw b).trace = if a = b then (rawWeight a : ℂ) else 0 := by
  rcases a with i | ⟨u, s⟩ <;> rcases b with j | ⟨v, t⟩
  · simp only [raw, rawWeight, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Sum.inl.injEq]
    rcases lt_trichotomy i j with h | h | h
    · simp [ne_of_lt h, diagonalValue_mul_of_lt h, sum_diagonalValue]
    · subst j
      simpa only [ite_true, Complex.ofReal_natCast, Complex.ofReal_mul] using sum_diagonalValue_sq i
    · simp_rw [mul_comm (diagonalValue i _), diagonalValue_mul_of_lt h]
      rw [ite_eq_right (ne_of_gt h), sum_diagonalValue]
  · simp [raw, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single, Matrix.diagonal_apply_ne
      _ (ne_of_lt v.2), Matrix.diagonal_apply_ne _ (ne_of_gt v.2)]
  · simp [raw, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.diagonal_apply_ne
      _ (ne_of_lt u.2), Matrix.diagonal_apply_ne _ (ne_of_gt u.2)]
  · have hrev : ¬ (u.1.1 = v.1.2 ∧ v.1.1 = u.1.2) := by
      rintro ⟨h₁, h₂⟩
      have hu := u.2
      rw [h₁, ← h₂] at hu
      exact (not_lt_of_gt v.2) hu
    by_cases huv : u = v
    · subst v
      cases s <;> cases t <;>
        norm_num [raw, rawWeight, upperValue, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
          ne_of_lt u.2, ne_of_gt u.2, Complex.I_mul_I]
    · have hsame : ¬ (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) := fun h =>
        huv (Subtype.ext (Prod.ext h.1 h.2))
      simp [raw, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_single_mul,
        huv, hrev, hsame, and_comm, eq_comm]

/-- A normalized Hermitian observable for each trace-free direction. -/
noncomputable def observable {D : ℕ} (a : Direction D) : Matrix (Fin D) (Fin D) ℂ :=
  (Real.sqrt (rawWeight a))⁻¹ • raw a

theorem observable_hermitian {D : ℕ} (a : Direction D) : (observable a).IsHermitian := by
  change (observable a)ᴴ = observable a
  simp [observable, Matrix.conjTranspose_smul, (raw_hermitian a).eq]

theorem observable_trace {D : ℕ} (a : Direction D) : (observable a).trace = 0 := by
  rw [observable, Matrix.trace_smul, raw_trace, smul_zero]

/-- The normalized observables are pairwise orthogonal under the trace pairing. -/
theorem observable_pair_trace {D : ℕ} (a b : Direction D) :
    (observable a * observable b).trace = if a = b then 1 else 0 := by
  rw [observable, observable, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    raw_pair_trace]
  by_cases h : a = b
  · subst b
    simp only [ite_true, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (rawWeight_pos a).le]
    exact inv_mul_cancel₀ (by exact_mod_cast (rawWeight_pos a).ne')
  · simp [h]

private def offDiagonalEquiv (D : ℕ) :
    Upper D × Bool ≃ {q : Fin D × Fin D // q.1 ≠ q.2} where
  toFun x := if x.2 then ⟨x.1.val.swap, (ne_of_lt x.1.property).symm⟩
    else ⟨x.1.val, ne_of_lt x.1.property⟩
  invFun q := if h : q.val.1 < q.val.2 then (⟨q.val, h⟩, false)
    else (⟨q.val.swap, lt_of_le_of_ne (le_of_not_gt h) q.property.symm⟩, true)
  left_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩
    cases b <;> simp [hij, not_lt_of_gt hij]
  right_inv := by
    intro q
    by_cases h : q.val.1 < q.val.2 <;> simp [h]

private def diagonalEquiv (D : ℕ) : {q : Fin D × Fin D // q.1 = q.2} ≃ Fin D where
  toFun q := q.val.1
  invFun i := ⟨(i, i), rfl⟩
  left_inv q := Subtype.ext (Prod.ext rfl q.property)
  right_inv _ := rfl

theorem card_direction (D : ℕ) [NeZero D] : Fintype.card (Direction D) = D ^ 2 - 1 := by
  let p : Fin D × Fin D → Prop := fun q => q.1 = q.2
  have h := Fintype.card_congr (Equiv.sumCompl p)
  rw [Fintype.card_sum, Fintype.card_congr (diagonalEquiv D),
    ← Fintype.card_congr (offDiagonalEquiv D)] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, pow_two]
  have hd := NeZero.pos D
  omega

/-- A product of trace-free directions on the selected frontier legs. -/
noncomputable def productObservable {D : ℕ} {o : ℕ} (a : Fin o → Direction D) :
    Matrix (Fin o → Fin D) (Fin o → Fin D) ℂ :=
  fun r s => ∏ j, observable (a j) (r j) (s j)

theorem card_product_directions (D : ℕ) [NeZero D] (o : ℕ) : Fintype.card (Fin o → Direction D) = (D ^ 2 - 1) ^ o := by
  rw [Fintype.card_fun, Fintype.card_fin, card_direction]

private theorem sum_product {D : ℕ} {o : ℕ} (f : Fin o → Fin D → ℂ) :
    (∑ x : Fin o → Fin D, ∏ j, f j (x j)) = ∏ j, ∑ r : Fin D, f j r := by
  simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ : Finset (Fin D)) f

theorem productObservable_hermitian {D : ℕ} {o : ℕ} (a : Fin o → Direction D) : (productObservable a).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, productObservable, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrFun (congrFun (observable_hermitian (a j)).eq (r j)) (s j)

theorem productObservable_trace {D : ℕ} {o : ℕ} (ho : 0 < o) (a : Fin o → Direction D) :
    (productObservable a).trace = 0 := by
  rw [Matrix.trace]
  change (∑ x : Fin o → Fin D, ∏ j, observable (a j) (x j) (x j)) = 0
  rw [sum_product (fun j r => observable (a j) r r)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, ho⟩ : Fin o)) (observable_trace (a ⟨0, ho⟩))

/-- The product trace pairing factors leg by leg and detects exactly equality
of all the coordinate labels. -/
theorem productObservable_pair_trace {D : ℕ} {o : ℕ} (a b : Fin o → Direction D) :
    (productObservable a * productObservable b).trace = if a = b then 1 else 0 := by
  calc
    _ = ∏ j, (observable (a j) * observable (b j)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, productObservable, ← Finset.prod_mul_distrib]
      have hInner (r : Fin o → Fin D) :
          (∑ s : Fin o → Fin D, ∏ j, observable (a j) (r j) (s j) * observable (b j) (s j) (r j)) =
            ∏ j, ∑ s : Fin D, observable (a j) (r j) s * observable (b j) s (r j) :=
        sum_product (fun j s => observable (a j) (r j) s * observable (b j) s (r j))
      simp_rw [hInner]
      exact sum_product (fun j r => ∑ s : Fin D, observable (a j) r s * observable (b j) s r)
    _ = _ := by
      simp only [observable_pair_trace]
      by_cases h : a = b
      · subst b
        simp
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem productObservable_frobenius_sq {D : ℕ} {o : ℕ} (a : Fin o → Direction D) :
    ‖productObservable a‖ ^ 2 = 1 := by
  rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, (productObservable_hermitian a).eq,
    productObservable_pair_trace, ite_eq_left rfl, Complex.one_re]

/-- Number the product basis by the same `Fin (5^o)` virtual register as the
Haar frontier estimate. The observable labels themselves still record the legs. -/
noncomputable def numberedObservable {D : ℕ} {o : ℕ} (a : Fin o → Direction D) :
    Matrix (Fin (D ^ o)) (Fin (D ^ o)) ℂ :=
  let e : Fin (D ^ o) ≃ (Fin o → Fin D) :=
    (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).trans (Fintype.equivFin _).symm
  (productObservable a).submatrix e e

theorem numberedObservable_hermitian {D : ℕ} {o : ℕ} (a : Fin o → Direction D) : (numberedObservable a).IsHermitian :=
  (productObservable_hermitian a).submatrix _

theorem numberedObservable_trace {D : ℕ} {o : ℕ} (ho : 0 < o) (a : Fin o → Direction D) :
    (numberedObservable a).trace = 0 := by
  rw [numberedObservable, Matrix.trace_submatrix_equiv, productObservable_trace ho]

theorem numberedObservable_frobenius_sq {D : ℕ} {o : ℕ} (a : Fin o → Direction D) : ‖numberedObservable a‖ ^ 2 = 1 := by
  rw [numberedObservable, Matrix.frobenius_norm_submatrix_equiv, productObservable_frobenius_sq]

/-- Number the `(D^2-1)^o` multi-indices for use in a finite Haar endpoint. -/
noncomputable def directionsEquiv (D : ℕ) [NeZero D] (o : ℕ) : Fin ((D ^ 2 - 1) ^ o) ≃ (Fin o → Direction D) :=
  (finCongr (card_product_directions D o).symm).trans (Fintype.equivFin _).symm

noncomputable section

/-- The identity direction has unit Hilbert–Schmidt norm. -/
def identityDirection (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (Real.sqrt (D : ℝ))⁻¹ • 1

def fullObservable {D : ℕ} : Option (Direction D) → Matrix (Fin D) (Fin D) ℂ
  | none => identityDirection D
  | some j => observable j

theorem fullObservable_hermitian {D : ℕ} (j : Option (Direction D)) : (fullObservable j).IsHermitian := by
  cases j with
  | none =>
    change (identityDirection D)ᴴ = identityDirection D
    simp [identityDirection, Matrix.conjTranspose_smul]
  | some j => exact observable_hermitian j

theorem fullObservable_pair_trace {D : ℕ} [NeZero D] (i j : Option (Direction D)) :
    (fullObservable i * fullObservable j).trace = if i = j then 1 else 0 := by
  cases i <;> cases j
  · simp only [fullObservable, identityDirection, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul, ← mul_assoc,
      Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, ite_true]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne D))
  · simp [fullObservable, identityDirection, Matrix.trace_smul, observable_trace]
  · simp [fullObservable, identityDirection, Matrix.trace_smul, observable_trace]
  · simpa only [fullObservable, Option.some.injEq] using observable_pair_trace _ _

/-- Flatten the two matrix indices into the single Hilbert–Schmidt coordinate index. -/
def flatten {ι : Type*} (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  toLp 2 fun i => A i.1 i.2

theorem flatten_inner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    ⟪flatten A, flatten B⟫_ℂ = (Aᴴ * B).trace := by
  simp only [flatten, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i => mul_comm _ _

theorem flatten_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ‖flatten A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, ← flatten_inner]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The normalized identity and trace-free observables span the full matrix space. -/
def fullBasis (D : ℕ) [NeZero D] :
    OrthonormalBasis (Option (Direction D)) ℂ (EuclideanSpace ℂ (Fin D × Fin D)) := by
  let b := fun j => flatten (fullObservable (D := D) j)
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪flatten (fullObservable i), flatten (fullObservable j)⟫_ℂ = _
    rw [flatten_inner, (fullObservable_hermitian i).eq, fullObservable_pair_trace]
  apply OrthonormalBasis.mk hb
  exact (hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_option, card_direction, Fintype.card_fin]
    have hD : 1 ≤ D ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne D))
    simpa only [pow_two] using Nat.sub_add_cancel hD)).ge

theorem fullBasis_apply {D : ℕ} [NeZero D] (j : Option (Direction D)) :
    fullBasis D j = flatten (fullObservable j) := by
  unfold fullBasis
  simp only [OrthonormalBasis.coe_mk]

theorem full_parseval {D : ℕ} [NeZero D] (A : Matrix (Fin D) (Fin D) ℂ) :
    (∑ j : Option (Direction D), ‖(A * fullObservable j).trace‖ ^ 2) = ‖A‖ ^ 2 := by
  have h := (fullBasis D).sum_sq_norm_inner_right (flatten A)
  simp only [fullBasis_apply, flatten_inner] at h
  rw [flatten_norm_sq] at h
  convert h using 2 with j
  rw [(fullObservable_hermitian j).eq, Matrix.trace_mul_comm]

/-- For trace-zero matrices, Parseval only uses the traceless coordinates. -/
theorem traceless_parseval {D : ℕ} [NeZero D] (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.trace = 0) :
    (∑ j : Direction D, ‖(A * observable j).trace‖ ^ 2) = ‖A‖ ^ 2 := by
  have h := full_parseval A
  simpa [Fintype.sum_option, fullObservable, identityDirection, Matrix.mul_smul,
    Matrix.trace_smul, hA] using h

end

end PEPSProofs.FrontierTracelessBasis
