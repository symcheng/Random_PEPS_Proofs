import PEPSProofs.LowCornerPurity
import PEPSProofs.FrontierTracelessBasis
import PEPSProofs.FrontierHaarBoundary
import QICLean.Algebra.FiniteKroneckerProduct
import QICLean.ManyBody.Sites.RegionMatrix

/-! Hilbert–Schmidt coordinates of the live, retained and traced legs
in the purity recursion, together with the selected signal coordinates.
A retained leg still contains its physical register. -/

open Matrix ManyBody Finset
open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierTracelessBasis

variable {D p : ℕ} {L I B : Type*} [Fintype L] [DecidableEq L]

inductive Mode where
  | live
  | retained
  | traced
  | selected
  deriving DecidableEq

def Label (D p : ℕ) : Mode → Type
  | .live => Option (Direction D)
  | .retained => Option (Direction (D * p))
  | .traced => Unit
  | .selected => Direction D

instance (D p : ℕ) (b : Mode) : Fintype (Label D p b) := by
  cases b <;> unfold Label <;> infer_instance

def test (D p : ℕ) : (b : Mode) → Label D p b → Operator (Leg D p)
  | .live, j => fullObservable j ⊗ₖ (1 : Operator (Fin p))
  | .retained, j => (fullObservable j).submatrix finProdFinEquiv finProdFinEquiv
  | .traced, _ => 1
  | .selected, j => observable j ⊗ₖ (1 : Operator (Fin p))

theorem test_hermitian (D p : ℕ) (b : Mode) (j : Label D p b) :
    (test D p b j).IsHermitian := by
  cases b
  · rw [test, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (fullObservable_hermitian j).eq]
  · exact (fullObservable_hermitian j).submatrix _
  · exact Matrix.isHermitian_one
  · rw [test, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (observable_hermitian j).eq]

abbrev FreshJoint (L : Type*) (D p : ℕ) := Operator (L → Leg D p)

def frameEnergy (m : L → Mode) (X : FreshJoint L D p) : ℝ :=
  ∑ j : ∀ l, Label D p (m l),
    ‖(X * rectKronecker (fun l ↦ test D p (m l) (j l))).trace‖ ^ 2

theorem frameEnergy_nonneg (m : L → Mode) (X : FreshJoint L D p) : 0 ≤ frameEnergy m X := by
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

section Complete

variable [Fintype I] [Fintype B] [DecidableEq B]

omit [Fintype B] in
theorem product_pair_trace (F : B → Operator I)
    (hf : ∀ i j, (F i * F j).trace = if i = j then 1 else 0)
    (a b : L → B) :
    (rectKronecker (F ∘ a) * rectKronecker (F ∘ b)).trace = if a = b then 1 else 0 := by
  rw [Matrix.rectKronecker_mul]
  have he : (rectKronecker (fun i ↦ F (a i) * F (b i))).trace =
      ∏ i, (F (a i) * F (b i)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.rectKronecker_apply]
    exact (Fintype.prod_sum (fun (i : L) (x : I) ↦ (F (a i) * F (b i)) x x)).symm
  simp only [Function.comp_def, he, hf, Fintype.prod_boole, ← funext_iff]

theorem product_parseval (F : B → Operator I)
    (hh : ∀ i, (F i).IsHermitian)
    (hf : ∀ i j, (F i * F j).trace = if i = j then 1 else 0)
    (hc : Fintype.card B = Fintype.card I ^ 2) (A : Operator (L → I)) :
    (∑ j : L → B, ‖(A * rectKronecker (F ∘ j)).trace‖ ^ 2) = ‖A‖ ^ 2 := by
  let M := fun j : L → B ↦ rectKronecker (F ∘ j)
  have hM (j : L → B) : (M j)ᴴ = M j := by
    simp only [M, Matrix.rectKronecker_conjTranspose, Function.comp_def, (hh _).eq]
  let a := fun j ↦ flatten (M j)
  have ha : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪flatten (M i), flatten (M j)⟫_ℂ = _
    rw [flatten_inner, hM]
    exact product_pair_trace F hf i j
  let E : OrthonormalBasis (L → B) ℂ (EuclideanSpace ℂ ((L → I) × (L → I))) :=
    OrthonormalBasis.mk ha (ha.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        hc, ← pow_mul, mul_comm 2, pow_mul, sq])).ge
  have ht := E.sum_sq_norm_inner_right (flatten A)
  simp only [E, OrthonormalBasis.coe_mk, a, flatten_inner, hM, flatten_norm_sq] at ht
  simpa only [M, Matrix.trace_mul_comm A] using ht

end Complete

theorem full_count (n : ℕ) [NeZero n] :
    Fintype.card (Option (Direction n)) = n ^ 2 := by
  rw [Fintype.card_option, card_direction]
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne n)))

def registers (L : Type*) (D p : ℕ) :
    (L → Leg D p) ≃ (L → Fin D) × (L → Fin p) :=
  Equiv.arrowProdEquivProdArrow L (fun _ ↦ Fin D) (fun _ ↦ Fin p)

def reduced (X : FreshJoint L D p) : Operator (L → Fin D) :=
  Matrix.partialTraceRight ((X : Operator _).submatrix (registers L D p).symm (registers L D p).symm)

theorem virtual_trace (X : FreshJoint L D p) (F : L → Operator (Fin D)) :
    (X * rectKronecker (fun l ↦ F l ⊗ₖ (1 : Operator (Fin p)))).trace =
      (reduced X * rectKronecker F).trace := by
  let e := registers L D p
  have he : rectKronecker (fun l ↦ F l ⊗ₖ (1 : Operator (Fin p))) =
      (rectKronecker F ⊗ₖ (1 : Operator (L → Fin p))).submatrix e e := by
    ext i j
    simp only [Matrix.rectKronecker_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      prod_mul_distrib, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
    rfl
  rw [he, ← Matrix.trace_submatrix_equiv e.symm,
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [← Matrix.trace_partialTraceRight_mul]
  rfl

theorem live_energy [NeZero D] (X : FreshJoint L D p) :
    frameEnergy (fun _ ↦ .live) X = ‖reduced X‖ ^ 2 := by
  rw [← product_parseval fullObservable fullObservable_hermitian fullObservable_pair_trace
    (by rw [full_count, Fintype.card_fin]) (reduced X)]
  change (∑ j : L → Option (Direction D),
    ‖(X * rectKronecker (fun l ↦ fullObservable (j l) ⊗ₖ (1 : Operator (Fin p)))).trace‖ ^ 2) = _
  simp only [virtual_trace, Function.comp_def]

def mask (R : Finset L) (b : Mode) (l : L) : Mode := if l ∈ R then b else .traced

def masked (R : Finset L) (F : R → Operator I) [DecidableEq I] (l : L) : Operator I :=
  if h : l ∈ R then F ⟨l, h⟩ else 1

def maskLabels (D p : ℕ) (R : Finset L) (b : Mode) :
    (∀ l, Label D p (mask R b l)) ≃ (R → Label D p b) := by
  letI (i : {l : L // l ∉ R}) : Unique (Label D p (mask R b i)) := by
    rw [mask, ite_eq_right i.property]
    exact inferInstanceAs (Unique Unit)
  exact (Equiv.piEquivPiSubtypeProd (fun l ↦ l ∈ R) (fun l ↦ Label D p (mask R b l))).trans
    (((Equiv.piCongrRight (fun i : R ↦ Equiv.cast (congrArg (Label D p)
      (show mask R b i.val = b from ite_eq_left i.property)))).prodCongr (Equiv.refl _)).trans
        (Equiv.prodUnique _ _))

omit [Fintype L] in
theorem masked_test (R : Finset L) (b : Mode) (j : ∀ l, Label D p (mask R b l)) :
    (fun l ↦ test D p (mask R b l) (j l)) =
      masked R (fun i ↦ test D p b (maskLabels D p R b j i)) := by
  funext l
  rw [masked]
  split
  next hl =>
    have he (a : Mode) (h : a = b) (q : Label D p a) :
        test D p a q = test D p b (Equiv.cast (congrArg (Label D p) h) q) := by
      subst a
      rfl
    exact he _ (show mask R b l = b from ite_eq_left hl) (j l)
  next hl =>
    have he (a : Mode) (h : a = .traced) (q : Label D p a) : test D p a q = 1 := by
      subst a
      rfl
    exact he _ (show mask R b l = .traced from ite_eq_right hl) (j l)

theorem mask_energy (R : Finset L) (b : Mode) (X : FreshJoint L D p) :
    frameEnergy (mask R b) X = ∑ j : R → Label D p b,
      ‖(X * rectKronecker (masked R (fun i ↦ test D p b (j i)))).trace‖ ^ 2 := by
  refine Fintype.sum_equiv (maskLabels D p R b) _ _ fun j ↦ ?_
  rw [masked_test]

theorem region_trace [Fintype I] [DecidableEq I]
    (R : Finset L) (X : Operator (L → I)) (F : R → Operator I) :
    (X * rectKronecker (masked R F)).trace =
      (regionMatrix X R * rectKronecker F).trace := by
  let β := fun _ : L ↦ I
  let e := cutEquiv β R
  have he : reindex e e (rectKronecker (masked R F)) =
      rectKronecker F ⊗ₖ (1 : Operator (ComplConfig β R)) := by
    have hx := reindex_cutEquiv_prodOp (X := β) (Y := β) (D := R) (masked R F)
    have hm (i : R) : masked R F i = F i := by rw [masked, dite_eq_left i.property]
    have hc (i : {l : L // l ∉ R}) : masked R F i = 1 := by rw [masked, dite_eq_right i.property]
    simp only [hm, hc, prodOp_one] at hx
    exact hx
  rw [← Matrix.trace_submatrix_equiv e.symm (X * _),
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  change (X.submatrix e.symm e.symm * reindex e e (rectKronecker (masked R F))).trace = _
  rw [he, ← Matrix.trace_partialTraceRight_mul]
  rfl

theorem retained_pair_trace [NeZero (D * p)] (i j : Option (Direction (D * p))) :
    (test D p .retained i * test D p .retained j).trace =
      if i = j then 1 else 0 := by
  change ((fullObservable i).submatrix finProdFinEquiv finProdFinEquiv *
    (fullObservable j).submatrix finProdFinEquiv finProdFinEquiv).trace = _
  rw [Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv,
    fullObservable_pair_trace]

theorem retained_energy [NeZero (D * p)] (R : Finset L) (X : FreshJoint L D p) :
    frameEnergy (mask R .retained) X = ‖regionMatrix X R‖ ^ 2 := by
  rw [mask_energy]
  simp_rw [region_trace]
  exact product_parseval (fun j : Option (Direction (D * p)) ↦ test D p .retained j)
    (test_hermitian D p .retained) retained_pair_trace
    (by rw [full_count, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) _

open scoped ComplexOrder in
theorem retained_le (h : Pair D p) (R : Finset L) (X : FreshJoint L D p)
    (hp : X.PosSemidef) (ht : X.trace = 1) : frameEnergy (mask R .retained) X ≤ 1 := by
  let _ : NeZero (D * p) := ⟨by
    have hc := card_leg_pos h
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc.ne'⟩
  rw [retained_energy]
  exact FrontierHaar.frobenius_sq_le_one_of_density _
    (regionMatrix_posSemidef (fun _ ↦ Leg D p) hp R) (by rw [trace_regionMatrix, ht])

theorem selected_energy (J : Finset L) (X : FreshJoint L D p) :
    frameEnergy (mask J .selected) X = ∑ j : J → Direction D,
      ‖(reduced X * rectKronecker (masked J (observable ∘ j))).trace‖ ^ 2 := by
  rw [mask_energy]
  refine sum_congr rfl fun j _ ↦ ?_
  have he : masked J (fun i ↦ test D p .selected (j i)) =
      (fun l ↦ masked J (observable ∘ j) l ⊗ₖ (1 : Operator (Fin p))) := by
    funext l
    unfold masked
    split
    · rfl
    · rw [Matrix.one_kronecker_one]
  rw [he, virtual_trace]

end PEPSProofs.LowCorner
