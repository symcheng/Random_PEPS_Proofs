import PEPSProofs.CheckerboardSevenFanWide

/-! Use the nine native dimer prices with every allowed white row count. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {a b m n : ℕ} {R I : Type*} [Fintype R] [Fintype I]

open SevenDimerCertificate (DimerSample dimerLaw dimerBlock all_gaussianDimer_noGifts_endpoints)

theorem pair_partner (x : Sample (Fin a × Fin 7)) (y : Sample (Fin b × Fin 7)) :
    paired a (partner x) y = gaussianDimerFrobenius x y := by
  change _ = (∑ i : Fin a, ∑ j : Fin b, Complex.normSq
    (∑ d : Fin 7, star (coordinate (i,d) x) * coordinate (j,d) y)) /
      ((a : ℝ) * b * (Fintype.card (Fin 7) : ℝ))
  rw [Fintype.card_fin, Nat.cast_ofNat]
  rfl

theorem measurable_partner : Measurable (partner (a := a)) := by
  apply Measurable.of_eval
  intro d
  apply Measurable.of_eval
  intro i
  simp only [partner, coordinate_apply]
  fun_prop

theorem pair_cost (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r)
    (e : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b) :
    (∫⁻ x, cost (wide e a b (partner x)) r ∂law (Fin a × Fin 7)) =
      ∫⁻ z, ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-r)) ∂dimerLaw a b := by
  let F (z : DimerSample a b) := readoutInverseEnergy r (gaussianDimerFrobenius z.1 z.2)
  have hm : Measurable F := (measurable_readoutInverseEnergy r).comp measurable_frobenius
  calc
    _ = ∫⁻ z, F z ∂dimerLaw a b := by
      rw [lintegral_prod _ hm.aemeasurable]
      simp_rw [wide_cost e h, pair_partner]
      rfl
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [gaussianDimerFrobenius_ae_pos ha hb (by decide : 0 < 7)] with z hz
      exact readoutInverseEnergy_of_pos hr hz

/-- The white endpoint has j+1 earlier neighbours, one of them marked. -/
def width (j : Fin 3) := 7 ^ j.val

def innerOrder (j : Fin 3) : Fin 7 × Fin (width j) ≃ Fin (7 * width j) :=
  finProdFinEquiv

theorem outer_card (i j : Fin 3) :
    Fintype.card (Leg 7 × Fin (width j)) = (dimerBlock i j).columns := by
  rw [Fintype.card_prod, Fintype.card_fin]
  change 14 * 7 ^ j.val = 1 * (2 * 7 ^ (j.val + 1))
  rw [pow_succ]
  ring

def outerOrder (i j : Fin 3) : Leg 7 × Fin (width j) ≃ Fin (dimerBlock i j).columns :=
  Fintype.equivFinOfCardEq (outer_card i j)

def bare (i j : Fin 3) (x : Sample (Fin (dimerBlock i j).rows × Fin 7)) :=
  wide (innerOrder j) (dimerBlock i j).rows (dimerBlock i j).columns (partner x)

theorem bare_price (i j : Fin 3) :
    (∫⁻ x, cost (bare i j x) (8 / 3) ∂law (Fin (dimerBlock i j).rows × Fin 7)) ≤
      price (dimerBlock i j) 0 := by
  have ha : 0 < (dimerBlock i j).rows := by
    change 0 < 1 * 7 ^ (i.val + 1)
    positivity
  have hb : 0 < (dimerBlock i j).columns := by
    change 0 < 1 * (2 * 7 ^ (j.val + 1))
    positivity
  unfold bare
  rw [pair_cost ha hb (by norm_num) (innerOrder j) (outerOrder i j)]
  exact all_gaussianDimer_noGifts_endpoints i j

theorem bare_measurable (i j : Fin 3) :
    Measurable (fun x ↦ cost (bare i j x) (8 / 3)) := by
  exact measurable_wide_cost measurable_partner (innerOrder j) (outerOrder i j) _ _

end PEPSProofs.ReadoutBorn.SevenBoundary
