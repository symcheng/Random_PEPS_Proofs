import PEPSProofs.CheckerboardSevenFanReceive
import PEPSProofs.CheckerboardSevenFanDonor

/-! One or two incoming independent links on the full seven-dimensional virtual legs. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {a b m n : ℕ}

theorem measurable_linkMatrix : Measurable (linkMatrix (D := 7)) := by
  refine Measurable.of_eval fun d ↦ Measurable.of_eval fun i ↦ ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 7 × Fin 2 ↦ ℂ) (d,i)).measurable.comp measurable_link

def twoLinks (y : Twins 7) :=
  linkMatrix y.1 ⊗ₖ linkMatrix y.2

theorem twoLinks_gram (y : Twins 7) :
    twoLinks y * (twoLinks y)ᴴ = pair y := by
  rw [twoLinks, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    link_gram, link_gram]
  rfl

theorem measurable_twoLinks : Measurable twoLinks := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact (measurable_linkMatrix.comp measurable_fst).eval_matrix.mul
    (measurable_linkMatrix.comp measurable_snd).eval_matrix

theorem one_cost (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t, cost (fed e a b linkMatrix t) (8 / 3) ∂arrivals (law (Leg 7)) (Fin 7) a) =
      TracedDimer.dimerMoment a b 1 := by
  rw [fed_cost _ e h a _ measurable_donor link_gram]
  exact one_moment ha hb

theorem two_cost (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t, cost (fed e a b twoLinks t) (8 / 3)
      ∂arrivals ((law (Leg 7)).prod (law (Leg 7))) (Fin 7 × Fin 7) a) =
      TracedDimer.dimerMoment a b 2 := by
  rw [fed_cost _ e h a _ measurable_twins twoLinks_gram]
  exact pair_moment ha hb

end PEPSProofs.ReadoutBorn.SevenBoundary
