import PEPSProofs.CheckerboardNineFields
import PEPSProofs.CheckerboardDirectActivity

/-! The original sharp one-root activity at the D = 9 sampling endpoint.
The same bound works for every exterior mask, including a history-dependent ball. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem activity (hD : 9 ≤ D) (H K : Finset TV) (y : H → Fin 2)
    (hHK : H ⊆ K) (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2) :
    let b := supportBoundaryCount Γ S
    (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂gaussianGraphLaw Γ D 2) ≤
      ENNReal.ofReal (47 * ((D : ℝ)⁻¹ ^ b * (ratio ^ ((b : ℝ) / 2) * 16 ^ (2 * (S.card : ℝ) / L)) *
        (price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card))) := by
  intro b
  have hd : 0 < D := by omega
  let u : K → Fin 2 := fun _ ↦ 0
  have hb := torus_fields (by exact_mod_cast hD : 9 ≤ (D : ℝ)) K u S v hv hvK hS
  have h (i : Fin 2) := (CheckerboardDirect.orientation (G := Γ)
    hd H K y u hHK B S v hv hvK a i i).trans hb
  have h₀₁ := wickRootOrientationMoment_re_nonneg (G := Γ) hd le_rfl zero_le_one
    (history H y) B S v a 0 1
  have h₁₀ := wickRootOrientationMoment_re_nonneg (G := Γ) hd le_rfl zero_le_one
    (history H y) B S v a 1 0
  rw [lintegral_deletionSharpActivity_sq_eq_wick]
  apply ENNReal.ofReal_le_ofReal
  simp only [Complex.add_re, Complex.sub_re]
  linarith only [h 0, h 1, h₀₁, h₁₀]

end PEPSProofs.ReadoutBorn.CheckerboardNine
