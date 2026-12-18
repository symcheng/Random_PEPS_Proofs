import PEPSProofs.CheckerboardWeightedSpin
import PEPSProofs.ReadoutHistory

/-! One marked root, two different exteriors, and exact physical lengths
on the unmeasured sites of the binary history. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

theorem orientation (hD : 0 < D) (H K : Finset V) (y : H → Fin 2) (b : K → Fin 2)
    (hHK : H ⊆ K) (B S : Finset V) (r : V) (hr : r ∈ S) (hrK : r ∈ K) (a k l : Fin 2) :
    (wickRootOrientationMoment G D 0 (history H y) B S r a k l).re ≤
      ∑ σ ∈ wickSupportFields S,
        (∏ x, ((bornSupportRowCount (bornSupportOutcome K b x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
          wickGraphSpinWeight G D σ := by
  refine wickRootOrientationMoment_re_le_product hD le_rfl zero_le_one
    (history H y) B S r hr a k l
    (fun x t ↦ ((bornSupportRowCount (bornSupportOutcome K b x) : ℝ)⁻¹) ^ wickSpinLength t)
    (fun _ _ ↦ by positivity) ?_
  intro x
  by_cases hx : x ∈ K
  · left
    simp [bornSupportOutcome, bornSupportRowCount, hx]
  right
  refine ⟨fun e ↦ hx (e.symm ▸ hrK), ?_⟩
  intro T π
  have h : effectWeight 0 (history H y) x = fun _ ↦ 1 / 2 := by
    funext j
    simp [effectWeight, history, mt (@hHK x) hx]
  rw [h, wickPhysicalFactor_traced, wickSpinLength_ofSubtype]
  simp [bornSupportOutcome, bornSupportRowCount, hx, one_div]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- The sharp single-root determinant uses two diagonal orientations.
The mixed terms are nonnegative and enter with negative signs. -/
theorem activity (hD : 10 ≤ D) (H K : Finset TV) (y : H → Fin 2)
    (hHK : H ⊆ K) (hK : ∀ x ∈ K, ∀ z ∈ K, ¬(Γ).Adj x z)
    (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2) :
    let c := CheckerboardWeighted.ten
    let b := supportBoundaryCount Γ S
    (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂gaussianGraphLaw Γ D 2) ≤
      ENNReal.ofReal (42 * (((1 / 2 : ℝ) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
        (c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (S.card : ℝ) / L) * c.bulk ^ S.card))) := by
  intro c b
  have hd : 0 < D := by omega
  let u : K → Fin 2 := fun _ ↦ 0
  have hb := c.torus_fields (D := D) (q := 2) hD (by decide) le_rfl K u hK S v hv hS
  have h (i : Fin 2) := (orientation (G := Γ) hd H K y u hHK B S v hv hvK a i i).trans hb
  have h₀₁ := wickRootOrientationMoment_re_nonneg (G := Γ) hd le_rfl zero_le_one
    (history H y) B S v a 0 1
  have h₁₀ := wickRootOrientationMoment_re_nonneg (G := Γ) hd le_rfl zero_le_one
    (history H y) B S v a 1 0
  rw [lintegral_deletionSharpActivity_sq_eq_wick]
  apply ENNReal.ofReal_le_ofReal
  simp only [Complex.add_re, Complex.sub_re]
  have h₀ := h 0
  have h₁ := h 1
  norm_num only [Nat.cast_ofNat] at h₀ h₁
  linarith only [h₀, h₁, h₀₁, h₁₀]

end PEPSProofs.ReadoutBorn.CheckerboardDirect
