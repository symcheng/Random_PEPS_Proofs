import PEPSProofs.CheckerboardSevenGiftDimerCycles
import Mathlib.Algebra.MvPolynomial.Funext

/-! Extracting the symmetric-group character used by the gifted-dimer
Wishart moments as an exact multivariate polynomial coefficient. -/

open Matrix MeasureTheory TensorPower PermutationRepresentation MvPolynomial
open scoped BigOperators Classical
noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The alternant with formal independent variables. -/
def wishartPolynomialAlternant {D : ℕ} (α : Fin D → ℕ) : MvPolynomial (Fin D) ℂ :=
  ∑ π : Equiv.Perm (Fin D), MvPolynomial.C (Equiv.Perm.sign π : ℂ) *
    ∏ i, MvPolynomial.X (π i) ^ α i

private theorem eval_wishartPolynomialAlternant {D : ℕ} (α : Fin D → ℕ) (y : Fin D → ℂ) :
    MvPolynomial.eval y (wishartPolynomialAlternant α) = Partition.alternant α y := by
  simp only [wishartPolynomialAlternant, MvPolynomial.eval_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Partition.alternant_eq_sum]

private theorem strictMono_permFin_eq_one {D : ℕ} (π : Equiv.Perm (Fin D)) (hπ : StrictMono π) : π = 1 := by
  have hBound (i : Fin D) : i.val ≤ (π i).val := by
    cases D with
    | zero => exact i.elim0
    | succ D =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j hj =>
        have hsj : j.castSucc < j.succ := Nat.lt_succ_self _
        have h := hπ hsj
        change (π j.castSucc).val < (π j.succ).val at h
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hj h)
  ext i
  change (π i).val = i.val
  by_contra! h
  have hlt := lt_of_le_of_ne (hBound i) (Ne.symm h)
  have hSum := Finset.sum_lt_sum (fun j _ ↦ hBound j) ⟨i, Finset.mem_univ _, hlt⟩
  rw [Equiv.sum_comp π (fun j : Fin D ↦ j.val)] at hSum
  exact (lt_irrefl _ hSum)

private theorem eq_and_perm_eq_one_of_strictAnti {D : ℕ} {α β : Fin D → ℕ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (π : Equiv.Perm (Fin D)) (h : β ∘ π = α) :
    β = α ∧ π = 1 := by
  have hMono : StrictMono π := by
    intro i j hij
    have hlt := hα hij
    have hEq (a : Fin D) : β (π a) = α a := congrFun h a
    rw [← hEq i, ← hEq j] at hlt
    by_contra! hle
    exact (not_lt_of_ge (hβ.antitone hle)) hlt
  have hId := strictMono_permFin_eq_one π hMono
  exact ⟨funext fun j ↦ by simpa only [hId, Function.comp_apply, Equiv.Perm.one_apply] using congrFun h j, hId⟩

private abbrev exponentFinsupp {D : ℕ} (α : Fin D → ℕ) : Fin D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

private theorem polynomial_x_pow_perm_monomial {D : ℕ} (α : Fin D → ℕ) (π : Equiv.Perm (Fin D)) :
    (∏ i, MvPolynomial.X (π i) ^ α i : MvPolynomial (Fin D) ℂ) =
      MvPolynomial.monomial (exponentFinsupp (α ∘ π.symm)) 1 := by
  let b := α ∘ π.symm
  have hPerm : (∏ i, MvPolynomial.X (π i) ^ α i : MvPolynomial (Fin D) ℂ) =
      ∏ i, MvPolynomial.X i ^ b i :=
    Fintype.prod_equiv π _ _ fun i ↦ by simp [b]
  have hExp : (∑ i : Fin D, Finsupp.single i (b i)) = exponentFinsupp b := by
    apply Finsupp.ext
    intro i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply b) i).symm
  rw [hPerm]
  simp_rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one, hExp]
  rfl

private theorem coeff_wishartPolynomialAlternant {D : ℕ} {α β : Fin D → ℕ}
    (hα : StrictAnti α) (hβ : StrictAnti β) :
    (wishartPolynomialAlternant β).coeff (exponentFinsupp α) =
      if β = α then (1 : ℂ) else 0 := by
  unfold wishartPolynomialAlternant
  rw [MvPolynomial.coeff_sum]
  simp_rw [polynomial_x_pow_perm_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin D))]
  · have hOne : (1 : Equiv.Perm (Fin D)).symm = Equiv.refl _ := rfl
    simp [hOne]
  · intro π _ hπ
    have hne : β ∘ π.symm ≠ α := by
      intro h
      have hId := (eq_and_perm_eq_one_of_strictAnti hα hβ π.symm h).2
      change π.symm = Equiv.refl _ at hId
      exact hπ (by simpa only [Equiv.symm_symm, Equiv.refl_symm, Equiv.Perm.one_def] using congrArg Equiv.symm hId)
    simp only [ite_eq_right hne, mul_zero]
  · simp

/-- The exact formal polynomial whose coefficients give the characters
in the normalized Gaussian mixed-trace moments. -/
def wishartCycleAlternantPolynomial {D k : ℕ} (σ : Equiv.Perm (Fin k)) : MvPolynomial (Fin D) ℂ :=
  wishartPolynomialAlternant (Partition.shiftedPart (0 : Fin D → ℕ)) *
    ∏ c : ReplicaCycles σ, ∑ j : Fin D, MvPolynomial.X j ^ replicaCycleLength c

private theorem wishartCycleAlternantPolynomial_eq_sum {D k : ℕ} (σ : Equiv.Perm (Fin k)) :
    wishartCycleAlternantPolynomial (D := D) σ =
      ∑ l : IrrepLabel (Equiv.Perm (Fin k)), if HasRows D l then
        MvPolynomial.C (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
          wishartPolynomialAlternant (Partition.shiftedPart (part D l)) else 0 := by
  apply MvPolynomial.funext
  intro y
  simp only [wishartCycleAlternantPolynomial, map_mul, MvPolynomial.eval_prod, eval_wishartPolynomialAlternant,
    MvPolynomial.eval_sum, map_pow, MvPolynomial.eval_X, apply_ite, MvPolynomial.eval_C, map_zero]
  exact wishartCharacter_cycleAlternant σ y

/-- The coefficient at the strictly descending shifted partition is
the corresponding character at the copy permutation, with no
character-table premise. -/
theorem wishartCharacter_eq_cycleAlternantCoefficient {D k : ℕ} (σ : Equiv.Perm (Fin k))
    (l : IrrepLabel (Equiv.Perm (Fin k))) (hl : HasRows D l) :
    (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace =
      (wishartCycleAlternantPolynomial σ).coeff (exponentFinsupp (Partition.shiftedPart (part D l))) := by
  rw [wishartCycleAlternantPolynomial_eq_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single l]
  · rw [ite_eq_left hl, MvPolynomial.coeff_C_mul, coeff_wishartPolynomialAlternant
      (Partition.strictAnti_shiftedPart (antitone_part l)) (Partition.strictAnti_shiftedPart (antitone_part l)),
      ite_eq_left rfl, mul_one]
  · intro j _ hj
    by_cases hjr : HasRows D j
    · have hne : Partition.shiftedPart (part D j) ≠ Partition.shiftedPart (part D l) := by
        intro h
        apply hj
        apply hasRows_iff_part hjr hl
        ext i
        have hi := congrFun h i
        simp only [Partition.shiftedPart] at hi
        omega
      rw [ite_eq_left hjr, MvPolynomial.coeff_C_mul, coeff_wishartPolynomialAlternant
        (Partition.strictAnti_shiftedPart (antitone_part l)) (Partition.strictAnti_shiftedPart (antitone_part j)),
        ite_eq_right hne, mul_zero]
    · simp only [ite_eq_right hjr, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · simp

/-- Move one cycle from the power-sum side to the alternant side of
the exact formal polynomial. This is an algebraic update suitable
for the finite character calculation. -/
theorem wishartPolynomialAlternant_mul_powerSum {D : ℕ} (α : Fin D → ℕ) (r : ℕ) :
    wishartPolynomialAlternant α * (∑ j, MvPolynomial.X j ^ r) =
      ∑ j : Fin D, wishartPolynomialAlternant (fun i ↦ α i + if i = j then r else 0) := by
  apply MvPolynomial.funext
  intro y
  simp only [map_mul, MvPolynomial.eval_sum, map_pow, MvPolynomial.eval_X, eval_wishartPolynomialAlternant]
  exact wishartAlternant_mul_powerSum α r y

/-- The manuscript's internal normalized Gaussian trace moment with
the abstract characters replaced by formal polynomial coefficients
and all Schur weights written explicitly. -/
theorem normalizedWishart_internalTracePowers_coefficient_sum {D b k : ℕ}
    (hD : 0 < D) (hDb : D ≤ b) (σ : Equiv.Perm (Fin k)) :
    (∫ x : QICLean.ComplexGaussian.Sample (Fin b × Fin D),
        (∏ c : ReplicaCycles σ, (normalizedGaussianWishart x ^ replicaCycleLength c).trace.re)
        ∂QICLean.ComplexGaussian.law (Fin b × Fin D)) =
      (∑ l : IrrepLabel (Equiv.Perm (Fin k)), if HasRows D l then
        (∏ j : Fin D, (((b - j.val).ascFactorial (part D l j) : ℕ) : ℂ)) *
          (wishartCycleAlternantPolynomial σ).coeff (exponentFinsupp (Partition.shiftedPart (part D l))) *
          (Partition.weylFormula (part D l) : ℂ)
        else 0).re / ((b * D).ascFactorial k : ℝ) := by
  rw [normalizedWishart_internalTracePowers_integral (hD.trans_le hDb) hD σ]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : HasRows D l
  · rw [ite_eq_left hl, wishart_fixScalar_eq_content_of_rows hDb l hl,
      wishartCharacter_eq_cycleAlternantCoefficient σ l hl]
    have h := congrArg Complex.ofReal (multiplicity_eq_weylFormula l hl)
    rw [Complex.ofReal_natCast] at h
    rw [h]
  · rw [ite_eq_right hl, multiplicity_eq_zero_of_not_hasRows hl, Nat.cast_zero, mul_zero]

#print axioms wishartCharacter_eq_cycleAlternantCoefficient
#print axioms wishartPolynomialAlternant_mul_powerSum
#print axioms normalizedWishart_internalTracePowers_coefficient_sum

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
