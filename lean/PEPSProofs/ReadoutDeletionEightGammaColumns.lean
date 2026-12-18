import PEPSProofs.ReadoutDeletionEightGammaRatio
import PEPSProofs.FreshSiteIntegral
import PEPSProofs.ReadoutClosedRows

/-! Split a complex Gaussian matrix into a selected column energy and
the independent complementary energy, with their exact Gamma laws. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem gaussianColumnEnergy_sum_measurePreserving_gamma {I : Type*} [Fintype I] {p : ℕ}
    (h : 0 < p * Fintype.card I) :
    MeasurePreserving (fun xs : I → Sample (Fin p) ↦ ∑ i, gaussianColumnEnergy (xs i))
      (gaussianColumnsLaw I p) (gammaMeasure (p * Fintype.card I : ℕ) 1) := by
  let e : (Fin p × I) ≃ Fin (p * Fintype.card I) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  have hReindex := reindexSample_measurePreserving e
  have hMeasure := (gaussianColumnEnergy_measurePreserving_gamma h).comp
    (hReindex.comp (gaussianArrayOfColumns_measurePreserving (ι := I) p))
  have hSum (xs : I → Sample (Fin p)) :
      gaussianColumnEnergy (reindexSample e (gaussianArrayOfColumns xs)) = ∑ i, gaussianColumnEnergy (xs i) := by
    unfold gaussianColumnEnergy
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordinate_reindexSample, e.symm_apply_apply, coordinate_apply, coordinate_apply]
    rfl
  have hfun : gaussianColumnEnergy ∘ (⇑(reindexSample e)) ∘ gaussianArrayOfColumns =
      fun xs : I → Sample (Fin p) ↦ ∑ i, gaussianColumnEnergy (xs i) := funext hSum
  rwa [hfun] at hMeasure

/-- The chosen column squared norm and the sum of the other column
squared norms are independent Gamma variables. -/
theorem gaussianColumnEnergy_split_measurePreserving_gamma {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (hp : 0 < p) (hI : 1 < Fintype.card I) (i : I) :
    MeasurePreserving (fun xs : I → Sample (Fin p) ↦
      (gaussianColumnEnergy (xs i), ∑ j : {j // j ≠ i}, gaussianColumnEnergy (xs j.val)))
      (gaussianColumnsLaw I p)
      ((gammaMeasure p 1).prod (gammaMeasure (p * (Fintype.card I - 1) : ℕ) 1)) := by
  let _ : Unique {j : I // j = i} := ⟨⟨⟨i, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  have hCard : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j : I ↦ j = i), Fintype.card_unique (α := {j : I // j = i})]
  have hpProd : 0 < p * Fintype.card {j : I // j ≠ i} := Nat.mul_pos hp (by omega)
  let σ : ∀ _ : I, Measure (Sample (Fin p)) := fun _ ↦ law (Fin p)
  have hSplit := splitFreshVertex_measurePreserving σ i
  have hRest := gaussianColumnEnergy_sum_measurePreserving_gamma (I := {j : I // j ≠ i}) hpProd
  have hSelected := gaussianColumnEnergy_measurePreserving_gamma hp
  let _ : IsProbabilityMeasure (gammaMeasure p 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast hp) zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure (p * Fintype.card {j : I // j ≠ i} : ℕ) 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast hpProd) zero_lt_one
  have hMeasure := Measure.measurePreserving_swap.comp ((hRest.prod hSelected).comp hSplit)
  rw [hCard] at hMeasure
  exact hMeasure

/-- The inverse diagonal-to-trace moment for the original Gaussian
matrix, in terms of its two independent Gamma variables. -/
theorem gaussianArray_diagonalFraction_inverse_lintegral {I : Type*} [Fintype I] [DecidableEq I]
    {p m : ℕ} (hp : m < p) (hI : 1 < Fintype.card I) (i : I) :
    (∫⁻ x, ENNReal.ofReal
      ((gaussianColumnEnergy (gaussianArrayColumns x i) /
        (∑ j, gaussianColumnEnergy (gaussianArrayColumns x j))) ^ (-(m : ℝ))) ∂law (Fin p × I)) =
      ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal ((Nat.choose m j : ℝ) *
        (Real.Gamma (p - (j : ℝ)) / Real.Gamma p) *
        (Real.Gamma ((p * (Fintype.card I - 1) : ℕ) + (j : ℝ)) / Real.Gamma (p * (Fintype.card I - 1) : ℕ))) := by
  let a : ℝ := p
  let b : ℝ := (p * (Fintype.card I - 1) : ℕ)
  have ha : (m : ℝ) < a := by unfold a; exact_mod_cast hp
  have hb : 0 < b := by
    unfold b
    exact_mod_cast (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < Fintype.card I - 1))
  let f (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((z.1 / (z.1 + z.2)) ^ (-(m : ℝ)))
  have hf : Measurable f := ((measurable_fst.div (measurable_fst.add measurable_snd)).pow_const _).ennreal_ofReal
  have hmap := (gaussianColumnEnergy_split_measurePreserving_gamma (by omega : 0 < p) hI i).comp
    (gaussianArrayColumns_measurePreserving p)
  have hSum (x : Sample (Fin p × I)) :
      (∑ j, gaussianColumnEnergy (gaussianArrayColumns x j)) =
        gaussianColumnEnergy (gaussianArrayColumns x i) +
          ∑ j : {j // j ≠ i}, gaussianColumnEnergy (gaussianArrayColumns x j.val) := by
    symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
    congr 1
    exact (Finset.sum_subtype (Finset.univ.erase i) (p := fun j : I ↦ j ≠ i) (fun j ↦ by simp)
      (fun j ↦ gaussianColumnEnergy (gaussianArrayColumns x j))).symm
  simp_rw [hSum]
  exact (hmap.lintegral_comp hf).trans (readoutGammaRatio_inverse_nat_lintegral (a := a) (b := b) ha hb)

end PEPSProofs.ReadoutBorn
