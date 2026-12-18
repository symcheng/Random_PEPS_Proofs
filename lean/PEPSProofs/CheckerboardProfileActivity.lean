import PEPSProofs.CheckerboardProfilePrices
import PEPSProofs.DenseBathSpin

/-! Orientation prices on the original torus before summing over supports.
Keep the one-predecessor saving separate from the fourfold seam cost. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

variable {D : ℕ}

theorem spin_pos (hd : 6 ≤ D) :
    0 < bulk D ∧ 0 < ratio D ∧ 1 ≤ seam D := by
  by_cases h : 7 ≤ D
  · by_cases h₁₃ : 13 ≤ D <;> norm_num [h, h₁₃, bulk, seam, ratio]
  rw [bulk, ite_eq_right (by omega : ¬13 ≤ D), ite_eq_right h, seam, ite_eq_right h]
  have hD : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  exact ⟨zero_lt_one.trans_le (CheckerboardGauge.charge_ge_one hD),
    (gauge_discount hd h).pos, by norm_num⟩

variable {L p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem activity (hd : 6 ≤ D) (hq : rows D ≤ p) (hp : 1 < p) (K : Finset TV) (a : K → Fin p)
    (hK : ∀ x ∈ K, ∀ y ∈ K, ¬(Γ).Adj x y)
    (U S : Finset TV) (v w : TV) (hvw : v ≠ w) (hv : v ∉ U)
    (hS : S ∈ crossRatioSupports Γ U v w) :
    let b := supportBoundaryCount Γ S
    (∫⁻ z, ENNReal.ofReal
      (crossRatioTwoHoleActivity (bornDefectRows (gaussianGraphRows z) K a) U S v w ^ 2)
        ∂gaussianGraphLaw Γ D p) ≤
      ENNReal.ofReal (8 * (((1 / (rows D : ℝ)) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        ((ratio D) ^ ((b : ℝ) / 2) * (seam D) ^ (2 * (S.card : ℝ) / L) * (bulk D) ^ S.card))) := by
  by_cases h : 7 ≤ D
  · obtain ⟨hD, hr, hb, ht, hm⟩ := weighted_prices h
    rw [ht, hb, hm]
    exact (scheme D).activity hD hr hq K a hK U S v w hvw hv hS
  intro b
  obtain ⟨hvS, hwS, _, hSU⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hConn := bornSupportConnected_of_crossRatioSupports hS
  have disc := gauge_discount hd h
  have h₀ := denseBath_gauge_orientation (rows_ge_two D) hq hd disc K a S v w 0 0 hvw hvS hwS hConn
  have h₁ := denseBath_gauge_orientation (rows_ge_two D) hq hd disc K a S v w 1 1 hvw hvS hwS hConn
  refine (crossRatioTwoHoleActivity_sq_lintegral_le_spin (by omega : p ≠ 0)
    (by omega : 0 < D) K a U S v w hvw hv hwS hSU).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [seam, bulk, ite_eq_right h, ite_eq_right (by omega : ¬13 ≤ D), b]
  linarith only [h₀, h₁]

end PEPSProofs.ReadoutBorn.CheckerboardProfile
