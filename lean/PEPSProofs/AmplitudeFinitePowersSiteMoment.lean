import PEPSProofs.AmplitudeFinitePowersUnitTransfer
import PEPSProofs.ReadoutDeletionEightWishartContent

/-! Evaluate the radial normalization exactly by the existing Wishart Gamma moment. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem rowScale_moment (k : ℕ) :
    (∫ x : Row I, rowScale x ^ k ∂law (Fin 1 × I)) =
      ((Fintype.card I : ℝ) ^ k)⁻¹ * ((Fintype.card I).ascFactorial k : ℝ) := by
  have hm : 0 < 1 * Fintype.card I := by simpa using Fintype.card_pos (α := I)
  have he := gaussianWishartRadial_rpow_lintegral (p := 1) (I := I) (s := (k : ℝ)) hm
    (by positivity)
  have hg := wishartGammaRatio_eq_ascFactorial hm k
  unfold wishartGammaRatio at hg
  have hh (x : Row I) : gaussianWishartRadial x = rowScale x := by
    rw [gaussianWishartRadial, row_trace_radius, Complex.ofReal_re, rowScale]
  simp_rw [hh, Real.rpow_natCast, hg, one_mul,
    Real.rpow_neg (by positivity : 0 ≤ (Fintype.card I : ℝ)), Real.rpow_natCast] at he
  have hn : ∀ᵐ x : Row I ∂law (Fin 1 × I), 0 ≤ rowScale x ^ k :=
    ae_of_all _ fun _ ↦ by unfold rowScale; positivity
  rw [integral_eq_lintegral_of_nonneg_ae hn (by unfold rowScale; fun_prop), he,
    ENNReal.toReal_ofReal (by positivity)]

def siteFourth (t : ℝ) := (1 + t) * (1 + 2 * t) * (1 + 3 * t)

theorem rowScale_fourth :
    (∫ x : Row I, rowScale x ^ 4 ∂law (Fin 1 × I)) = siteFourth (Fintype.card I : ℝ)⁻¹ := by
  rw [rowScale_moment, siteFourth]
  norm_num [Nat.ascFactorial]
  have hp : 0 < (Fintype.card I : ℝ) := by positivity
  field_simp

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem unit_fourth [Fact (2 < L)] (U : Finset TV) :
    (∫ x, partition U x ^ 4 ∂Domain.law L D) = siteFourth ((D : ℝ)⁻¹ ^ 4) ^ U.card *
      ∫ x, unitZ U x ^ 4 ∂Domain.law L D := by
  rw [unit_moment]
  congr 1
  simp [gaussianGraphSiteLaw, rowScale_fourth, SiteIndex, TNLean.PEPS.card_torusIncidentEdge,
    inv_pow]

def lengthCount (k : ℕ) :=
  (Finset.univ.filter fun σ : WickSpin ↦ wickSpinLength σ = k).card

theorem length_counts :
    lengthCount 0 = 1 ∧ lengthCount 1 = 6 ∧ lengthCount 2 = 11 ∧ lengthCount 3 = 6 := by
  decide +kernel

theorem fourth_sum (t : ℝ) :
    (∑ σ : WickSpin, t ^ wickSpinLength σ) = siteFourth t := by
  have hm : ∀ σ ∈ (Finset.univ : Finset WickSpin), wickSpinLength σ ∈ Finset.range 4 := by
    intro σ _
    apply Finset.mem_range.mpr
    simpa only [wickSpinDistance, inv_one, one_mul] using
      Nat.lt_succ_of_le (wickSpinDistance_le_three 1 σ)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  have hf (k : ℕ) : (∑ σ : WickSpin with wickSpinLength σ = k, t ^ wickSpinLength σ) =
      (lengthCount k : ℝ) * t ^ k := by
    rw [lengthCount, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  obtain ⟨h0, h1, h2, h3⟩ := length_counts
  simp only [hf, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, siteFourth]
  push_cast
  ring

theorem star_sum (D : ℕ) (s : WickSpin) :
    (∑ u : WickSpin, wickSpinEdgeWeight D s u ^ 4) = siteFourth ((D : ℝ)⁻¹ ^ 4) := by
  rw [← fourth_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun u ↦ ?_
  change ((D : ℝ)⁻¹ ^ wickSpinLength (s⁻¹ * u)) ^ 4 = ((D : ℝ)⁻¹ ^ 4) ^ wickSpinLength (s⁻¹ * u)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end PEPSProofs.AmplitudeFinitePowers
