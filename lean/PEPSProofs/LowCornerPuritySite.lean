import PEPSProofs.LowCornerPurityFrames
import PEPSProofs.CheckerboardRootHaarSigned

/-! The four choices of a local readout in the presence of arbitrary
side legs. The leg singled out by `turn` is the only one integrated. -/

open Matrix MeasureTheory Finset PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierTracelessBasis FrontierParseval FrontierFive

variable {D p : ℕ} {L I : Type*} [Fintype L] [DecidableEq L]

abbrev Rest (l : L) := {i : L // i ≠ l}

def turn (l : L) (U : Rotation D p) : L → Rotation D p :=
  fun i ↦ if i = l then U else 1

def spin (W : L → Rotation D p) (X : FreshJoint L D p) : FreshJoint L D p :=
  let K := rectKronecker (fun i ↦ (W i).val)
  Kᴴ * X * K

private theorem kron_split (l : L) (F : L → Operator I) :
    let e := Equiv.funSplitAt l I
    rectKronecker F =
      (F l ⊗ₖ rectKronecker (fun i : Rest l ↦ F i.val)).submatrix e e := by
  intro e
  ext x y
  rw [Matrix.rectKronecker_apply, ← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i = l)]
  let _ : Fintype {i : L // i = l} := Subtype.fintype _
  let _ : Unique {i : L // i = l} :=
    ⟨⟨⟨l, rfl⟩⟩, fun i ↦ Subtype.ext i.property⟩
  rw [Fintype.prod_unique]
  rfl

private theorem spin_at (l : L) (U : Rotation D p) (X : FreshJoint L D p) :
    let e := (Equiv.funSplitAt l (Leg D p)).symm
    let K := (star U : Operator (Leg D p)) ⊗ₖ (1 : Operator (Rest l → Leg D p))
    (spin (turn l U) X).submatrix e e =
      K * X.submatrix e e * Kᴴ := by
  intro e K
  let A := rectKronecker (fun i ↦ (turn l U i).val)
  have he : A.submatrix e e = Kᴴ := by
    rw [show A = _ from kron_split l (fun i ↦ (turn l U i).val)]
    have hr (i : Rest l) : turn l U i = 1 := ite_eq_right i.property
    simp only [Matrix.submatrix_submatrix, e, Equiv.self_comp_symm, Matrix.submatrix_id_id,
      hr, show turn l U l = U from ite_eq_left rfl]
    change (U.val ⊗ₖ rectKronecker (fun _ : Rest l ↦ (1 : Operator (Leg D p)))) =
      (U.valᴴ ⊗ₖ (1 : Operator (Rest l → Leg D p)))ᴴ
    rw [Matrix.rectKronecker_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose]
  change (Aᴴ * X * A).submatrix e e = _
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
    ← Matrix.conjTranspose_submatrix, he, Matrix.conjTranspose_conjTranspose]

def coefficient (l : L) (m : Rest l → Mode) (X : FreshJoint L D p)
    (j : ∀ i, Label D p (m i)) : Operator (Leg D p) :=
  let e := (Equiv.funSplitAt l (Leg D p)).symm
  readRight (X.submatrix e e) (rectKronecker fun i ↦ test D p (m i) (j i))

theorem coefficient_hermitian (l : L) (m : Rest l → Mode) (X : FreshJoint L D p)
    (hx : X.IsHermitian) (j : ∀ i, Label D p (m i)) :
    (coefficient l m X j).IsHermitian := by
  apply readRight_isHermitian _ (hx.submatrix _)
  rw [Matrix.IsHermitian, Matrix.rectKronecker_conjTranspose]
  simp only [(test_hermitian _ _ _ _).eq]

theorem read_conjugate {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (K : Operator I) (T : Operator (I × R)) (F : Operator R) :
    let A := K ⊗ₖ (1 : Operator R)
    readRight (A * T * Aᴴ) F = K * readRight T F * Kᴴ := by
  intro A
  let Φ := (mulRightLinearMap I ℂ Kᴴ).comp (mulLeftLinearMap I ℂ K)
  have he : Matrix.tensorMapId Φ T = A * T * Aᴴ := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rw [Matrix.tensorMapId_apply]
    change (K * Matrix.bipartiteSlice T r s * Kᴴ) i j = _
    simp only [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
    simp [Matrix.bipartiteSlice]
  rw [← he, Cut.readRight_tensorMapId]
  rfl

private theorem coefficient_spin (l : L) (m : Rest l → Mode) (X : FreshJoint L D p)
    (j : ∀ i, Label D p (m i)) (U : Rotation D p) :
    coefficient l m (spin (turn l U) X) j =
      (star U : Operator (Leg D p)) * coefficient l m X j * (U : Operator (Leg D p)) := by
  dsimp only [coefficient]
  rw [spin_at, read_conjugate]
  change _ * (U.valᴴ)ᴴ = _
  rw [Matrix.conjTranspose_conjTranspose]

def siteEnergy (b : Mode) (A : Operator (Leg D p)) : ℝ :=
  ∑ j, ‖(A * test D p b j).trace‖ ^ 2

theorem energy_split (l : L) (m : L → Mode) (X : FreshJoint L D p) :
    frameEnergy m X = ∑ j, siteEnergy (m l) (coefficient l (m ∘ Subtype.val) X j) := by
  unfold frameEnergy siteEnergy
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.piSplitAt l (fun i ↦ Label D p (m i))) _ _ fun j ↦ ?_
  let e := Equiv.funSplitAt l (Leg D p)
  rw [kron_split l, ← Matrix.trace_submatrix_equiv e.symm (X * _),
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  simp only [Matrix.submatrix_submatrix, show Equiv.funSplitAt l (Leg D p) = e from rfl,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [Cut.trace_tensor_observable]
  rfl

def siteOutput (l : L) (m : Rest l → Mode) (b : Mode) (X : FreshJoint L D p) (U : Rotation D p) : ℝ :=
  ∑ j, siteEnergy b ((star U : Operator (Leg D p)) * coefficient l m X j * U.val)

theorem energy_turn (l : L) (m : L → Mode) (X : FreshJoint L D p) (U : Rotation D p) :
    frameEnergy m (spin (turn l U) X) = siteOutput l (m ∘ Subtype.val) (m l) X U := by
  rw [energy_split l]
  simp only [coefficient_spin, siteOutput]

theorem energy_update (l : L) (m : L → Mode) (b : Mode) (X : FreshJoint L D p) (U : Rotation D p) :
    frameEnergy (Function.update m l b) (spin (turn l U) X) =
      siteOutput l (m ∘ Subtype.val) b X U := by
  have he : Function.update m l b ∘ (Subtype.val : Rest l → L) = m ∘ Subtype.val :=
    funext fun i ↦ Function.update_of_ne i.property _ _
  rw [energy_turn, Function.update_self, he]

private theorem live_parseval [NeZero D] (Y : Operator (Leg D p)) :
    siteEnergy .live Y = ‖Matrix.partialTraceRight Y‖ ^ 2 := by
  change (∑ i : Option (Direction D), ‖(Y * (fullObservable i ⊗ₖ (1 : Operator (Fin p)))).trace‖ ^ 2) = _
  simp_rw [← Matrix.trace_partialTraceRight_mul]
  exact full_parseval _

theorem site_live (h : Pair D p) (l : L) (m : Rest l → Mode)
    (X : FreshJoint L D p) (U : Rotation D p) :
    siteOutput l m .live X U = familyOutput (coefficient l m X) U := by
  let _ : NeZero D := ⟨by have := h.bounds.1; omega⟩
  refine sum_congr rfl fun j _ ↦ ?_
  exact live_parseval _

theorem site_selected (h : Pair D p) (l : L) (m : Rest l → Mode)
    (X : FreshJoint L D p) (U : Rotation D p) :
    siteOutput l m .selected X U = familyOutput (fun j ↦ center (coefficient l m X j)) U := by
  let _ : NeZero D := ⟨by have := h.bounds.1; omega⟩
  refine sum_congr rfl fun j _ ↦ ?_
  let A := coefficient l m X j
  have he (i : Direction D) :
      (compress A U * observable i).trace = (compress (center A) U * observable i).trace := by
    rw [compress_center h, center, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, observable_trace, smul_zero, sub_zero]
  change (∑ i : Direction D, ‖(((star U : Operator (Leg D p)) * A * U.val) * (observable i ⊗ₖ (1 : Operator (Fin p)))).trace‖ ^ 2) = _
  simp_rw [← Matrix.trace_partialTraceRight_mul]
  change (∑ i : Direction D, ‖(compress A U * observable i).trace‖ ^ 2) = _
  simp_rw [he]
  exact traceless_parseval _ ((compress_trace _ _).trans (center_trace (card_leg_pos h) _))

theorem site_traced (l : L) (m : Rest l → Mode) (X : FreshJoint L D p) (U : Rotation D p) :
    siteOutput l m .traced X U = familyMarginal (coefficient l m X) := by
  refine sum_congr rfl fun j _ ↦ ?_
  let A := coefficient l m X j
  change (∑ _ : Unit, ‖((star U : Operator (Leg D p)) * A * U.val * 1).trace‖ ^ 2) = _
  rw [Fintype.sum_unique, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show U.val * (star U : Operator (Leg D p)) = 1 from U.property.2, Matrix.one_mul]

theorem site_retained (h : Pair D p) (l : L) (m : Rest l → Mode)
    (X : FreshJoint L D p) (U : Rotation D p) :
    siteOutput l m .retained X U = familyMass (coefficient l m X) := by
  let _ : NeZero (D * p) := ⟨by
    have hc := card_leg_pos h
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc.ne'⟩
  refine sum_congr rfl fun j _ ↦ ?_
  let A := coefficient l m X j
  let Y := (star U : Operator (Leg D p)) * A * U.val
  let e : Leg D p ≃ Fin (D * p) := finProdFinEquiv
  change (∑ i : Option (Direction (D * p)), ‖(Y * (fullObservable i).submatrix e e).trace‖ ^ 2) =
    ‖A‖ ^ 2
  have he (i : Option (Direction (D * p))) :
      (Y * (fullObservable i).submatrix e e).trace =
        (Y.submatrix e.symm e.symm * fullObservable i).trace := by
    rw [← Matrix.trace_submatrix_equiv e.symm (Y * _),
      ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  simp_rw [he]
  rw [full_parseval, Matrix.frobenius_norm_submatrix_equiv]
  exact (Matrix.frobeniusNormSq_mul_unitary _ _ U.property).trans
    (Matrix.frobeniusNormSq_unitary_mul _ _ (star U).property)

/-- Integrating one shared rotation replaces the live leg by two
nonnegative contributions. The signal itself is unchanged on the right. -/
theorem turn_comparison (h : Pair D p) (l : L) (m : L → Mode) (hm : m l = .live)
    (J : Finset L) (A X : FreshJoint L D p) (ha : A.IsHermitian) (hx : X.IsHermitian) :
    let E := fun r U ↦ frameEnergy r (spin (turn l U) A) *
                        frameEnergy (mask J .selected) (spin (turn l U) X)
    let b := decide (l ∈ J)
    let μ := unitaryHaar (Leg D p)
    (∫ U, E m U ∂μ) ≤
      marginal D p b * (∫ U, E (Function.update m l .traced) U ∂μ) +
      whole D p b * (∫ U, E (Function.update m l .retained) U ∂μ) := by
  intro E b μ
  let r := m ∘ (Subtype.val : Rest l → L)
  let t := mask J .selected ∘ (Subtype.val : Rest l → L)
  have ha' := coefficient_hermitian l r A ha
  have hx' := coefficient_hermitian l t X hx
  dsimp only [E, μ, b]
  simp_rw [energy_update, energy_turn, hm, site_live h, site_traced, site_retained h,
    integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  by_cases hj : l ∈ J
  · have he : mask J .selected l = .selected := ite_eq_left hj
    simp only [he, decide_eq_true hj, site_selected h]
    exact weighted_selected h _ _ ha' (fun i ↦ center_hermitian (hx' i))
      (fun _ ↦ center_trace (card_leg_pos h) _)
  · have he : mask J .selected l = .traced := ite_eq_right hj
    simp only [he, decide_eq_false hj, site_traced, integral_const, probReal_univ, one_smul]
    exact le_of_eq (weighted_unselected h _ ha' _)

end PEPSProofs.LowCorner
