import PEPSProofs.CheckerboardWardNormalization

/-! Evaluate the three local Haar projections against the full input
operator. Unselected white legs act by identity on the two signal
copies, including their physical coordinates. -/

open Matrix Finset PermutationRepresentation TensorPower
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {k : ℕ} {D L I : Type*} [DecidableEq D]

def cbWardExtend (B : Matrix (Fin k → D) (Fin k → D) ℂ) :
    Matrix (Fin (k+2) → D) (Fin (k+2) → D) ℂ :=
  fun y x ↦ if ∀ v : Fin (k+2), k ≤ v.val → x v = y v then
    B (y ∘ Fin.castLEEmb (by omega)) (x ∘ Fin.castLEEmb (by omega)) else 0

omit [DecidableEq D] in
theorem cbWard_pad_eq (p : Equiv.Perm (Fin k)) (x y : Fin (k+2) → D) :
    let e := Fin.castLEEmb (show k ≤ k + 2 by omega)
    copyPerm D (k+2) (cbWardDensityOnly p) x = y ↔
      (∀ v : Fin (k+2), k ≤ v.val → x v = y v) ∧ copyPerm D k p (x ∘ e) = y ∘ e := by
  intro e
  have he (i : Fin k) : (cbWardDensityOnly p).symm (e i) = e (p.symm i) :=
    Equiv.Perm.extendDomain_apply_image p.symm e.toEquivRange i
  have ho (v : Fin (k+2)) (hv : k ≤ v.val) : (cbWardDensityOnly p).symm v = v :=
    cbWard_density_only p.symm v hv
  change (fun j ↦ x ((cbWardDensityOnly p).symm j)) = y ↔ _
  constructor
  · rintro rfl
    exact ⟨fun v hv ↦ congrArg x (ho v hv).symm, funext fun i ↦ by
      change x (e (p.symm i)) = x ((cbWardDensityOnly p).symm (e i))
      rw [he]⟩
  · rintro ⟨hf, hm⟩
    funext v
    by_cases hv : k ≤ v.val
    · rw [ho v hv, hf v hv]
    · let i : Fin k := ⟨v.val, by omega⟩
      have hvi : v = e i := rfl
      rw [hvi, he]
      exact congrFun hm i

variable [Fintype D]

theorem cbWard_extend_sum (c : Equiv.Perm (Fin k) → ℂ) :
    cbWardExtend (∑ p, c p • permOp (copyPerm D k) p) =
      ∑ p, c p • permOp (copyPerm D (k+2)) (cbWardDensityOnly p) := by
  ext y x
  simp only [cbWardExtend, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    permOp_apply_apply, cbWard_pad_eq]
  by_cases h : ∀ v : Fin (k+2), k ≤ v.val → x v = y v
  · simp only [ite_eq_left h, and_iff_right h]
  · simp only [ite_eq_right h, not_and_of_not_left _ h,
      ↓reduceIte, mul_zero, sum_const_zero]

variable [Fintype L] [DecidableEq L] (J : Finset L)
  (g : I → Equiv.Perm (Fin k))

def cbWardRoute (σ : L → Equiv.Perm (Fin k)) (x : Fin k → L → D) :=
  fun v l ↦ x ((σ l).symm v) l

omit [Fintype D] [DecidableEq D] in
theorem cbWard_route_iff (s : J → Equiv.Perm (Fin k)) (t : (Jᶜ : Finset L) → I)
    (x y : Fin k → L → D) :
    cbWardRoute (cbWardLocalPerms J g s t) x = y ↔
      (∀ l : (Jᶜ : Finset L), copyPerm D k (g (t l)) (fun v ↦ x v l) = (fun v ↦ y v l)) ∧
      (∀ l : J, copyPerm D k (s l) (fun v ↦ x v l) = (fun v ↦ y v l)) := by
  constructor
  · rintro rfl
    constructor
    · intro l
      funext v
      simp only [cbWardRoute, cbWardLocalPerms, dite_eq_right (mem_compl.mp l.property)]
      rfl
    · intro l
      funext v
      rw [cbWardRoute, cbWard_selected_perm]
      rfl
  · rintro ⟨ht, hs⟩
    funext v l
    unfold cbWardRoute cbWardLocalPerms
    split
    next h => exact congrFun (hs ⟨l, h⟩) v
    next h => exact congrFun (ht ⟨l, mem_compl.mpr h⟩) v

def cbWardObservable (C B : Matrix (Fin k → D) (Fin k → D) ℂ) :
    Matrix (Fin k → L → D) (Fin k → L → D) ℂ :=
  fun y x ↦ (∏ l : (Jᶜ : Finset L), B (fun v ↦ y v l) (fun v ↦ x v l)) *
    ∏ l : J, C (fun v ↦ y v l) (fun v ↦ x v l)

variable [Fintype I]

theorem cbWard_observable_apply (c : Equiv.Perm (Fin k) → ℂ) (d : I → ℂ)
    (x y : Fin k → L → D) :
    cbWardObservable J (∑ p, c p • permOp (copyPerm D k) p)
        (∑ i, d i • permOp (copyPerm D k) (g i)) y x =
      ∑ t : (Jᶜ : Finset L) → I, ∑ s : J → Equiv.Perm (Fin k),
        if cbWardRoute (cbWardLocalPerms J g s t) x = y
          then (∏ l, d (t l)) * ∏ l, c (s l) else 0 := by
  simp only [cbWardObservable, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    permOp_apply_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Fintype.prod_boole,
    sum_mul_sum]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ ?_
  simp only [cbWard_route_iff, ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  split_ifs <;> rfl

def cbWardTest (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (C B : Matrix (Fin k → D) (Fin k → D) ℂ) :=
  (Matrix.of (fun x y : Fin k → L → D ↦ ∏ v, A v (x v) (y v)) * cbWardObservable J C B).trace

theorem cbWard_test_sum (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (c : Equiv.Perm (Fin k) → ℂ) (d : I → ℂ) :
    cbWardTest J A (∑ p, c p • permOp (copyPerm D k) p)
      (∑ i, d i • permOp (copyPerm D k) (g i)) = cbWardExpansion J g A c d := by
  simp only [cbWardTest, trace, diag_apply, Matrix.mul_apply, of_apply,
    cbWard_observable_apply, cbWardExpansion, cbWardContraction, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
    arg 2; ext t
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun x _ ↦ ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [mul_comm, mul_assoc]
  rfl

abbrev CbWardWhiteOp (L : Type*) := Matrix (L → CbWardWhite) (L → CbWardWhite) ℂ

def cbWardTest2 (M : CbWardWhiteOp L) :=
  cbWardTest J (fun _ ↦ M) (unitaryTwirl (cbWardWhiteProbe cbWardPair 1 (1 / 6))) 1

theorem cbWard_test_pair (M : CbWardWhiteOp L) :
    cbWardTest2 J M = cbWardExpansion2 J M := by
  have hI : (1 : Matrix (Fin 2 → CbWardWhite) (Fin 2 → CbWardWhite) ℂ) =
      ∑ _ : Unit, (1 : ℂ) • permOp (copyPerm CbWardWhite 2) 1 := by
    ext
    simp [Matrix.one_apply]
  rw [cbWardTest2, cbWard_haar_expansion (by decide : 2 ≤ 12), hI,
    cbWard_test_sum J (fun _ : Unit ↦ 1)]
  simp only [cbWardExpansion, Fintype.sum_unique, prod_const_one, one_mul]
  rfl

def cbWardTest4 (X : Fin 4 → CbWardWhiteOp L) :=
  cbWardTest J X (unitaryTwirl (cbWardWhiteProbe cbWardAll4 cbWardDensity4 (1 / 6)))
    (cbWardExtend (unitaryTwirl (cbWardWhiteProbe cbWardPair 1 0)))

theorem cbWard_test_four (X : Fin 4 → CbWardWhiteOp L) :
    cbWardTest4 J X = cbWardExpansion4 J X := by
  rw [cbWardTest4, cbWard_haar_expansion (by decide : 4 ≤ 12),
    cbWard_haar_expansion (by decide : 2 ≤ 12), cbWard_extend_sum, cbWard_test_sum]
  rfl

def cbWardTest6 (Y : Fin 6 → CbWardWhiteOp L) :=
  cbWardTest J Y (unitaryTwirl (cbWardWhiteProbe cbWardAll6 cbWardDensity6 (1 / 6)))
    (cbWardExtend (unitaryTwirl (cbWardWhiteProbe cbWardAll4 cbWardDensity4 0)))

theorem cbWard_test_six (Y : Fin 6 → CbWardWhiteOp L) :
    cbWardTest6 J Y = cbWardExpansion6 J Y := by
  rw [cbWardTest6, cbWard_haar_expansion (by decide : 6 ≤ 12),
    cbWard_haar_expansion (by decide : 4 ≤ 12), cbWard_extend_sum, cbWard_test_sum]
  rfl

/-- Product of the actual projected observables, with a common two-copy
normalization. The separate rotation of the random input is not used here. -/
theorem cbWard_white_prices (hL : Fintype.card L = 3)
    (X : Fin 4 → CbWardWhiteOp L) (Y : Fin 6 → CbWardWhiteOp L)
    (hx : CbWardSignalInput J 2 3 X) (hy : CbWardSignalInput J 4 5 Y)
    (he : X 2 = Y 4) (hh : (X 2).IsHermitian) :
    ‖cbWardTest4 J X‖ ≤ cbWardLegPrice false J.card * (cbWardTest2 J (X 2)).re ∧
    ‖cbWardTest6 J Y‖ ≤ cbWardLegPrice true J.card * (cbWardTest2 J (X 2)).re := by
  rw [cbWard_test_four, cbWard_test_six, cbWard_test_pair]
  exact cbWard_expansion_prices J hL X Y hx hy he hh

theorem cbWard_white_purity (hL : Fintype.card L = 3)
    (X : Fin 4 → CbWardWhiteOp L) (Y : Fin 6 → CbWardWhiteOp L)
    (hx : CbWardSignalInput J 2 3 X) (hy : CbWardSignalInput J 4 5 Y)
    (he : X 2 = Y 4) (hh : (X 2).IsHermitian) :
    ‖cbWardTest4 J X‖ ≤ 274 / 1000 * (cbWardTest2 J (X 2)).re ∧
    ‖cbWardTest6 J Y‖ ≤ 94 / 1000 * (cbWardTest2 J (X 2)).re := by
  rw [cbWard_test_four, cbWard_test_six, cbWard_test_pair]
  exact cbWard_finite_purity J hL X Y hx hy he hh

end PEPSProofs.ReadoutBorn
