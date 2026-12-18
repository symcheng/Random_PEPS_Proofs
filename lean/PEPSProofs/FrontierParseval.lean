import PEPSProofs.FrontierMatrixSectors
import PEPSProofs.FrontierTracelessBasis

/-! Trace coordinates for the identity and traceless sectors of tensor-product matrices. -/

open Matrix WithLp
open scoped BigOperators ComplexConjugate InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierParseval

open FrontierMatrixSectors FrontierTracelessBasis

noncomputable section

variable {D : ℕ}

section ReadRight

variable {α β : Type*} [Fintype α] [Fintype β]

private def block (A : Matrix (α × β) (α × β) ℂ) (i j : α) : Matrix β β ℂ :=
  fun r s => A (i, r) (j, s)

/-- Take the trace coordinate of the right register, keeping the left
spectator indices as matrix entries. -/
def readRight (A : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ) : Matrix α α ℂ :=
  fun i j => (block A i j * B).trace

omit [Fintype α] in
theorem readRight_apply (A : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ) (i j : α) :
    readRight A B i j = ∑ r : β, ∑ s : β, A (i, r) (j, s) * B s r := rfl

omit [Fintype α] in
private theorem readRight_apply_pair (A : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ) (i j : α) :
    readRight A B i j = ∑ q : β × β, A (i, q.1) (j, q.2) * B q.2 q.1 := by
  rw [readRight_apply]
  exact (Fintype.sum_prod_type (fun q : β × β => A (i, q.1) (j, q.2) * B q.2 q.1)).symm

private theorem frobenius_blocks (A : Matrix (α × β) (α × β) ℂ) :
    ‖A‖ ^ 2 = ∑ i : α, ∑ j : α, ‖block A i j‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_prod_type, block]
  exact Fintype.sum_congr _ _ fun _ => Finset.sum_comm

omit [Fintype α] in
theorem readRight_one [DecidableEq β] (A : Matrix (α × β) (α × β) ℂ) :
    readRight A 1 = Matrix.partialTraceRight A := by
  ext i j
  simp only [readRight, Matrix.mul_one, Matrix.trace, Matrix.diag_apply, block, Matrix.partialTraceRight_apply]

omit [Fintype α] in
theorem readRight_rightTracelessPart (A : Matrix (α × Fin D) (α × Fin D) ℂ)
    (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.trace = 0) :
    readRight (rightTracelessPart A) H = readRight A H := by
  ext i j
  let E : Matrix (Fin D) (Fin D) ℂ := (1 / (D : ℂ) : ℂ) • 1
  have hBlock : block (rightTracelessPart A) i j = block A i j - (Matrix.partialTraceRight A i j) • E := by
    ext r s
    change A (i, r) (j, s) - (Matrix.partialTraceRight A ⊗ₖ E) (i, r) (j, s) =
      A (i, r) (j, s) - (Matrix.partialTraceRight A i j) * E r s
    rw [Matrix.kronecker_apply]
  simp only [readRight, hBlock, sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    E, one_mul, hH, smul_zero, sub_zero]

private theorem right_parseval_zero [NeZero D] (A : Matrix (α × Fin D) (α × Fin D) ℂ)
    (hA : Matrix.partialTraceRight A = 0) :
    (∑ j : (Direction D), ‖readRight A (observable j)‖ ^ 2) = ‖A‖ ^ 2 := by
  rw [frobenius_blocks A]
  simp only [Matrix.frobenius_norm_sq_eq_sum, readRight]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  have hTrace : (block A i j).trace = 0 := by
    change Matrix.partialTraceRight A i j = 0
    rw [hA, Matrix.zero_apply]
  rw [← Matrix.frobenius_norm_sq_eq_sum]
  exact traceless_parseval _ hTrace

theorem right_parseval [NeZero D] (A : Matrix (α × Fin D) (α × Fin D) ℂ) :
    (∑ j : (Direction D), ‖readRight A (observable j)‖ ^ 2) = ‖rightTracelessPart A‖ ^ 2 := by
  have h := right_parseval_zero (rightTracelessPart A) (partialTraceRight_rightTracelessPart A)
  simpa only [readRight_rightTracelessPart A _ (observable_trace _)] using h

end ReadRight

/-- Exchange the two rightmost registers while keeping the spectator index. -/
private def moveRight (α β γ : Type*) : ((α × γ) × β) ≃ ((α × β) × γ) :=
  (Equiv.prodAssoc _ _ _).trans (((Equiv.refl α).prodCongr (Equiv.prodComm γ β)).trans
    (Equiv.prodAssoc _ _ _).symm)

section TwoReads

variable {α β γ : Type*} [Fintype β] [Fintype γ]

private theorem readRight_swap (A : Matrix ((α × β) × γ) ((α × β) × γ) ℂ)
    (B : Matrix β β ℂ) (C : Matrix γ γ ℂ) :
    readRight (readRight (A.submatrix (moveRight α β γ) (moveRight α β γ)) B) C =
      readRight (readRight A C) B := by
  ext i j
  simp only [readRight_apply_pair, Matrix.submatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun p => Fintype.sum_congr _ _ fun q => ?_
  change A ((i, p.1), q.1) ((j, p.2), q.2) * B p.2 p.1 * C q.2 q.1 =
    A ((i, p.1), q.1) ((j, p.2), q.2) * C q.2 q.1 * B p.2 p.1
  ring

private theorem readRight_tensor (A : Matrix (α × (β × γ)) (α × (β × γ)) ℂ)
    (B : Matrix β β ℂ) (C : Matrix γ γ ℂ) :
    let e : ((α × β) × γ) ≃ α × (β × γ) := Equiv.prodAssoc α β γ
    readRight A (B ⊗ₖ C) = readRight (readRight (A.submatrix e e) C) B := by
  intro e
  ext i j
  simp only [readRight_apply_pair, Matrix.submatrix_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type (fun p : (β × β) × (γ × γ) =>
    A (e ((i, p.1.1), p.2.1)) (e ((j, p.1.2), p.2.2)) * C p.2.2 p.2.1 * B p.1.2 p.1.1)]
  refine Fintype.sum_equiv (Equiv.prodProdProdComm β γ β γ) _ _ fun p => ?_
  change A (i, p.1) (j, p.2) * (B p.2.1 p.1.1 * C p.2.2 p.1.2) =
    A (i, p.1) (j, p.2) * C p.2.2 p.1.2 * B p.2.1 p.1.1
  ring

end TwoReads

/-- The sole omitted-leg direction is the unnormalized identity, so its
coordinate is the ordinary partial trace. -/
def LegDirection (D : ℕ) : Bool → Type
  | false => Unit
  | true => (Direction D)

instance (D : ℕ) (b : Bool) : Fintype (LegDirection D b) := by
  cases b
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (Direction D))

def legObservable : (b : Bool) → LegDirection D b → Matrix (Fin D) (Fin D) ℂ
  | false, _ => 1
  | true, j => observable j

/-- Tensor product of the requested trace-free directions, with identity at
each omitted leg. The head coordinate corresponds to the last `Register`
factor, as in `FrontierSectors.projectedMarginalSquared`. -/
def sectorObservable : (n : ℕ) → (choose : Fin n → Bool) →
    (∀ j, LegDirection D (choose j)) → Matrix (Register D n) (Register D n) ℂ
  | 0, _, _ => fun _ _ => 1
  | n + 1, choose, j => sectorObservable n (Fin.tail choose) (Fin.tail j) ⊗ₖ legObservable (choose 0) (j 0)

private def frontierSplit (n : ℕ) (α : Type*) : ((α × Register D n) × Fin D) ≃ α × Register D (n + 1) :=
  Equiv.prodAssoc α (Register D n) (Fin D)

private theorem read_sectorObservable_succ {n : ℕ} {α : Type*}
    (A : Matrix (α × Register D (n + 1)) (α × Register D (n + 1)) ℂ)
    (choose : Fin (n + 1) → Bool) (head : LegDirection D (choose 0))
    (tail : ∀ j : Fin n, LegDirection D (choose j.succ)) :
    readRight A (sectorObservable (n + 1) choose (Fin.cons head tail)) =
      readRight (readRight (A.submatrix (frontierSplit n α) (frontierSplit n α))
        (legObservable (choose 0) head)) (sectorObservable n (Fin.tail choose) tail) := by
  rw [sectorObservable, Fin.cons_zero, Fin.tail_cons]
  exact readRight_tensor A _ _

private theorem readRight_zero {α β : Type*} [Fintype β] (B : Matrix β β ℂ) :
    readRight (0 : Matrix (α × β) (α × β) ℂ) B = 0 := by
  ext i j
  simp [readRight_apply]

/-- The Hilbert–Schmidt squared norm of a frontier sector is precisely the sum
of squared coordinates against the tensor-product family of traceless
observables on the selected registers. Omitted registers use the ordinary
trace, and the spectator matrix indices are retained in every coordinate. -/
theorem projectedMarginalSquared_eq_coordinates [NeZero D] (n : ℕ) {α : Type*} [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (choose : Fin n → Bool) :
    projectedMarginalSquared n α A choose =
      ∑ j : (∀ i, LegDirection D (choose i)), ‖readRight A (sectorObservable n choose j)‖ ^ 2 := by
  induction n generalizing α with
  | zero =>
    let _ : Unique (Register D 0) := inferInstanceAs (Unique Unit)
    let e : α ≃ α × Register D 0 := (Equiv.prodUnique α (Register D 0)).symm
    change ‖A‖ ^ 2 = _
    rw [Fintype.sum_unique]
    have hRead : readRight A (sectorObservable 0 choose default) = A.submatrix e e := by
      ext i j
      change (∑ r : Register D 0, ∑ s : Register D 0, A (i, r) (j, s) * (1 : ℂ)) = A (e i) (e j)
      simp only [Fintype.sum_unique, mul_one]
      rfl
    rw [hRead, Matrix.frobenius_norm_submatrix_equiv]
  | succ n ih =>
    obtain ⟨⟨b, c⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective choose
    let selection : Fin (n + 1) → Bool := Fin.cons b c
    change projectedMarginalSquared (n + 1) α A selection =
      ∑ j : (∀ i, LegDirection D (selection i)), ‖readRight A (sectorObservable (n + 1) selection j)‖ ^ 2
    let split := A.submatrix (frontierSplit n α) (frontierSplit n α)
    cases b
    · let e := Fin.consEquiv (fun i : Fin (n + 1) => LegDirection D (selection i))
      rw [← e.sum_comp]
      have hFalse (head : LegDirection D (selection 0)) : legObservable (selection 0) head = 1 := rfl
      simp only [e, Fin.consEquiv_apply, Fintype.sum_prod_type, read_sectorObservable_succ, hFalse, readRight_one]
      change 1 * projectedMarginalSquared n α (Matrix.partialTraceRight split) c =
        ∑ _ : Unit, ∑ j : (∀ i, LegDirection D (c i)),
          ‖readRight (Matrix.partialTraceRight split) (sectorObservable n c j)‖ ^ 2
      rw [one_mul, Fintype.sum_unique]
      exact ih _ _
    · let e := Fin.consEquiv (fun i : Fin (n + 1) => LegDirection D (selection i))
      rw [← e.sum_comp]
      simp only [e, Fin.consEquiv_apply, Fintype.sum_prod_type, read_sectorObservable_succ]
      let C := rightTracelessPart split
      let moved := C.submatrix (moveRight α (Register D n) (Fin D)) (moveRight α (Register D n) (Fin D))
      change projectedMarginalSquared n (α × Fin D) moved c =
        ∑ head : (Direction D), ∑ tail : (∀ i, LegDirection D (c i)),
          ‖readRight (readRight split (observable head)) (sectorObservable n c tail)‖ ^ 2
      rw [ih, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun tail => ?_
      let B := sectorObservable n c tail
      let Y := readRight moved B
      have hY : Matrix.partialTraceRight Y = 0 := by
        rw [← readRight_one, show readRight Y 1 = readRight (readRight C 1) B from readRight_swap C B 1,
          readRight_one, partialTraceRight_rightTracelessPart, readRight_zero]
      calc
        _ = ∑ head : (Direction D), ‖readRight Y (observable head)‖ ^ 2 := (right_parseval_zero Y hY).symm
        _ = _ := by
          refine Fintype.sum_congr _ _ fun head => ?_
          change ‖readRight (readRight moved B) (observable head)‖ ^ 2 = _
          rw [show readRight (readRight moved B) (observable head) = readRight (readRight C (observable head)) B
            from readRight_swap C B _, readRight_rightTracelessPart _ _ (observable_trace head)]

/-- The normalized identity directions of the tensor-product decomposition
give the exact `D⁻¹` factor per omitted leg in the full sector norm. -/
theorem sectorSquared_eq_coordinates [NeZero D] (n : ℕ) {α : Type*} [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (choose : Fin n → Bool) :
    sectorSquared n α A choose = (1 / (D : ℝ) : ℝ) ^ omittedCount choose *
      (∑ j : (∀ i, LegDirection D (choose i)), ‖readRight A (sectorObservable n choose j)‖ ^ 2) := by
  rw [sectorSquared_eq_projMarginal, projectedMarginalSquared_eq_coordinates]

/-- Convert the recursive frontier register to one assignment per selected leg.
The coordinate numbered zero belongs to the rightmost register factor. -/
def registerLabels : (n : ℕ) → Register D n ≃ (Fin n → Fin D)
  | 0 => @Equiv.ofUnique (Register D 0) (Fin 0 → Fin D) (inferInstanceAs (Unique Unit)) inferInstance
  | n + 1 => (Equiv.prodComm (Register D n) (Fin D)).trans
      (((Equiv.refl (Fin D)).prodCongr (registerLabels n)).trans (Fin.consEquiv fun _ => Fin D))

/-- A sector observable is the product of the corresponding single-leg observables. -/
theorem sectorObservable_entries (n : ℕ) (choose : Fin n → Bool) (j : ∀ i, LegDirection D (choose i))
    (r s : Register D n) : sectorObservable n choose j r s =
      ∏ i : Fin n, legObservable (choose i) (j i) (registerLabels n r i) (registerLabels n s i) := by
  induction n with
  | zero => simp [sectorObservable]
  | succ n ih =>
    change sectorObservable n (fun i => choose i.succ) (fun i => j i.succ) r.1 s.1 *
      legObservable (choose 0) (j 0) r.2 s.2 = _
    rw [ih, Fin.prod_univ_succ, mul_comm]
    congr 1

/-- The all-traceless family used by the sector recursion is the same
tensor-product family used by the Gaussian and Haar readouts. -/
theorem sectorObservable_all_traceless (n : ℕ) (label : Fin n → (Direction D)) :
    sectorObservable n (fun _ => true) label =
      (productObservable label).submatrix (registerLabels n) (registerLabels n) := by
  induction n with
  | zero =>
    ext i j
    simp [sectorObservable, productObservable]
  | succ n ih =>
    ext i j
    let a : Register D n × Fin D := i
    let b : Register D n × Fin D := j
    change sectorObservable n (fun _ => true) (Fin.tail label) a.1 b.1 * observable (label 0) a.2 b.2 = _
    rw [ih (Fin.tail label)]
    simp only [Matrix.submatrix_apply, productObservable, Fin.prod_univ_succ]
    have hzero (x : Register D n × Fin D) : registerLabels (n + 1) x 0 = x.2 := by
      change Fin.cons (α := fun _ => Fin D) x.2 (registerLabels n x.1) 0 = x.2
      exact Fin.cons_zero _ _
    have hsucc (x : Register D n × Fin D) (l : Fin n) :
        registerLabels (n + 1) x l.succ = registerLabels n x.1 l := by
      change Fin.cons (α := fun _ => Fin D) x.2 (registerLabels n x.1) l.succ = _
      exact Fin.cons_succ _ _ _
    change (∏ l : Fin n, observable (label l.succ) (registerLabels n a.1 l) (registerLabels n b.1 l)) *
      observable (label 0) a.2 b.2 =
        observable (label 0) (registerLabels (n + 1) a 0) (registerLabels (n + 1) b 0) *
          ∏ l : Fin n, observable (label l.succ) (registerLabels (n + 1) a l.succ) (registerLabels (n + 1) b l.succ)
    simp_rw [hzero, hsucc]
    exact mul_comm _ _

/-- The sector coordinates detect vanishing of the projected Hilbert–Schmidt
matrix, including with an unprojected spectator register. -/
theorem projectedMarginalSquared_eq_zero_iff [NeZero D] (n : ℕ) {α : Type*} [Fintype α]
    (A : Matrix (α × Register D n) (α × Register D n) ℂ) (choose : Fin n → Bool) :
    projectedMarginalSquared n α A choose = 0 ↔
      ∀ j : (∀ i, LegDirection D (choose i)), readRight A (sectorObservable n choose j) = 0 := by
  rw [projectedMarginalSquared_eq_coordinates]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/-- The tensor-product family with the normalized identity included on every
register as the `none` direction. -/
def fullProductObservable : (n : ℕ) → (Fin n → Option (Direction D)) → Matrix (Register D n) (Register D n) ℂ
  | 0, _ => fun _ _ => 1
  | n + 1, j => fullProductObservable n (Fin.tail j) ⊗ₖ fullObservable (j 0)

theorem fullProductObservable_hermitian (n : ℕ) (j : Fin n → Option (Direction D)) :
    (fullProductObservable n j).IsHermitian := by
  induction n with
  | zero =>
    ext r s
    change star (1 : ℂ) = 1
    exact star_one ℂ
  | succ n ih =>
    change (fullProductObservable n (Fin.tail j) ⊗ₖ fullObservable (j 0))ᴴ =
      fullProductObservable n (Fin.tail j) ⊗ₖ fullObservable (j 0)
    rw [Matrix.conjTranspose_kronecker, (ih _).eq,
      (fullObservable_hermitian (j 0)).eq]

open Classical in
theorem fullProductObservable_pair_trace [NeZero D] (n : ℕ) (a b : Fin n → Option (Direction D)) :
    (fullProductObservable n a * fullProductObservable n b).trace = if a = b then 1 else 0 := by
  induction n with
  | zero =>
    let _ : Unique (Register D 0) := inferInstanceAs (Unique Unit)
    change (∑ _r : Register D 0, ∑ _s : Register D 0, (1 : ℂ) * 1) = _
    simp [Subsingleton.elim a b]
  | succ n ih =>
    change ((fullProductObservable n (Fin.tail a) ⊗ₖ fullObservable (a 0)) *
      (fullProductObservable n (Fin.tail b) ⊗ₖ fullObservable (b 0))).trace = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      ih, fullObservable_pair_trace]
    by_cases ht : Fin.tail a = Fin.tail b
    · by_cases hh : a 0 = b 0
      · have h : a = b := by
          rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, ht, hh]
        simp [h]
      · have h : a ≠ b := fun h => hh (congrFun h 0)
        simp [ht, hh, h]
    · have h : a ≠ b := fun h => ht (congrArg Fin.tail h)
      simp [ht, h]

/-- The `(D²)^n` product observables span the full complex matrix space, so no
Hilbert–Schmidt directions are missing from the sector decomposition. -/
def fullProductBasis (D : ℕ) [NeZero D] (n : ℕ) :
    OrthonormalBasis (Fin n → Option (Direction D)) ℂ (EuclideanSpace ℂ (Register D n × Register D n)) := by
  classical
  let b := fun j => flatten (fullProductObservable (D := D) n j)
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪flatten (fullProductObservable n i), flatten (fullProductObservable n j)⟫_ℂ = _
    rw [flatten_inner, (fullProductObservable_hermitian n i).eq, fullProductObservable_pair_trace]
  apply OrthonormalBasis.mk hb
  exact (hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, card_direction, register_card, ← mul_pow]
    have hD : 1 ≤ D ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne D))
    rw [Nat.sub_add_cancel hD, pow_two])).ge

end

end PEPSProofs.FrontierParseval
