import PEPSProofs.CheckerboardSevenPointProbe
import PEPSProofs.CheckerboardSevenFanNative
import PEPSProofs.CheckerboardSevenTracedOperations

/-! Identify the native singleton integrals for zero, one and two independent arrivals. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained
open scoped Kronecker MatrixOrder

variable {a : ℕ} {B J : Type*} [Fintype B] [Fintype J]

open TracedDimer (singleMoment)

theorem vacuum_mean (x : Sample (Fin a × Unit)) :
    energy (rawRows x) vacuum / (a : ℝ) =
      gaussianColumnMean (reindexSample (Equiv.prodUnique (Fin a) Unit) x) := by
  simp only [energy_eq, rawRows, vacuum, one_mul, Fintype.sum_unique,
    norm_star, gaussianColumnMean, gaussianColumnEnergy, coordinate_reindexSample]
  rfl

theorem zero_point (ha : 0 < a) :
    pointMoment a (8 / 3) vacuum = singleMoment a 0 := by
  have hm : Measurable (fun z : Sample (Fin a) ↦
      readoutInverseEnergy (8 / 3) (gaussianColumnMean z)) := by
    apply (measurable_readoutInverseEnergy _).comp
    change Measurable (fun z : Sample (Fin a) ↦ gaussianColumnMean z)
    simp only [gaussianColumnMean, gaussianColumnEnergy, norm_coordinate_sq]
    fun_prop
  rw [singleMoment]
  simp_rw [pointMoment, vacuum_mean]
  refine ((reindexSample_measurePreserving (Equiv.prodUnique (Fin a) Unit)).lintegral_comp hm).trans ?_
  apply lintegral_congr_ae
  filter_upwards [gaussianColumnEnergy_ae_pos ha] with z hz
  exact readoutInverseEnergy_of_pos (by norm_num) (div_pos hz (by exact_mod_cast ha))

theorem one_point (ha : 0 < a) :
    (∫⁻ y, pointMoment a (8 / 3) (link y) ∂law (Leg 7)) = singleMoment a 1 := by
  exact probe_average (A := donorDensity) link_gram (fun _ _ ↦ measurable_donor.eval_matrix)
    (donor_trace (by decide : 0 < 7)) ha (by norm_num)

theorem two_point (ha : 0 < a) :
    (∫⁻ y, pointMoment a (8 / 3) (attach (link y.2) (link y.1))
      ∂(law (Leg 7)).prod (law (Leg 7))) = singleMoment a 2 := by
  exact probe_average (A := pair) twoLinks_gram pair_entry
    (pair_trace (by decide : 0 < 7)) ha (by norm_num)

end PEPSProofs.ReadoutBorn.SevenBoundary
