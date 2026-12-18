import PEPSProofs.CheckerboardSevenGraphPairArrays
import PEPSProofs.CheckerboardSevenFanNative
import PEPSProofs.CheckerboardSevenRetainedReceiver

/-! Recover the zero, one and two arrival laws, with no prior choice of graph row order. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained
open SevenDimerCertificate (DimerSample dimerLaw)
open TracedDimer (dimerMoment)

variable {a b : ℕ}

def dropUnit (a : ℕ) := (Equiv.refl (Fin a)).prodCongr (Equiv.prodUnique (Fin 7) Unit)

theorem array_empty (z : Sample (Fin b × Fin 7)) (x : Sample (Fin a × (Fin 7 × Unit))) :
    arrayEnergy vacuum z x = gaussianDimerFrobenius (reindexSample (dropUnit a) x) z := by
  change _ = (∑ i : Fin a, ∑ j : Fin b, Complex.normSq
    (∑ d : Fin 7, star (coordinate (i,d) (reindexSample (dropUnit a) x)) * coordinate (j,d) z)) /
      ((a : ℝ) * b * (Fintype.card (Fin 7) : ℝ))
  simp only [arrayEnergy, pairEnergy, energy_eq, Fintype.sum_prod_type, Fintype.sum_unique,
    attach, emission, vacuum, whiteRows, rawRows, PiLp.toLp_apply, one_mul, mul_one,
    Complex.sq_norm, coordinate_reindexSample, Fintype.card_fin, Nat.cast_ofNat]
  simp only [mul_comm (coordinate _ z)]
  rfl

theorem zero_array (ha : 0 < a) (hb : 0 < b) :
    arrayMoment a b (8 / 3) vacuum = dimerMoment a b 0 := by
  let F (p : DimerSample a b) :=
    readoutInverseEnergy (8 / 3) (gaussianDimerFrobenius p.1 p.2)
  have hm : Measurable F := (measurable_readoutInverseEnergy _).comp measurable_frobenius
  rw [dimerMoment, readoutDimerDimensionMoment_eq_frobenius ha hb (by decide) (by norm_num)]
  refine Eq.trans (b := ∫⁻ p, F p ∂dimerLaw a b) ?_ ?_
  · rw [lintegral_prod_symm _ hm.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    simp_rw [array_empty]
    exact (reindexSample_measurePreserving (dropUnit a)).lintegral_comp
      (hm.comp (measurable_prodMk_right (y := z)))
  · apply lintegral_congr_ae
    filter_upwards [gaussianDimerFrobenius_ae_pos ha hb (by decide : 0 < 7)] with p hp
    exact readoutInverseEnergy_of_pos (by norm_num) hp

theorem one_array (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ y, arrayMoment a b (8 / 3) (link y) ∂law (Leg 7)) = dimerMoment a b 1 := by
  exact (array_average a b (8 / 3) (A := donorDensity) link_gram
    (fun _ _ ↦ measurable_donor.eval_matrix)).trans (one_moment ha hb)

theorem two_array (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ y, arrayMoment a b (8 / 3) (attach (link y.2) (link y.1))
      ∂(law (Leg 7)).prod (law (Leg 7))) = dimerMoment a b 2 := by
  exact (array_average a b (8 / 3) (A := pair) twoLinks_gram pair_entry).trans (pair_moment ha hb)

end PEPSProofs.ReadoutBorn.SevenBoundary
