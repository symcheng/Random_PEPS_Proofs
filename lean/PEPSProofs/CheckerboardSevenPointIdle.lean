import PEPSProofs.CheckerboardSevenPointBlock

/-! An inactive vertex passes even a correlated incoming purification through at unit cost. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

theorem idle_rows (U : Finset V) (hv : v ∉ U) (A : SiteRows G D 2)
    (i : B → SiteIndex G D v) (hi : Function.Injective i) (c : B → ℂ) :
    (∑ o, ‖∑ b, c b * physicalField A U v (i b) o‖ ^ 2) = ∑ b, ‖c b‖ ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [physicalField, partialAmplitude, hv, ite_false, mul_zero, Finset.sum_const_zero,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  symm
  refine Fintype.sum_of_injective i hi _ _ ?_ ?_
  · intro t ht
    have h (b : B) : i b ≠ t := fun h ↦ ht ⟨b,h⟩
    simp [h]
  · intro b
    rw [Finset.sum_eq_single b]
    · simp
    · intro t _ ht
      rw [ite_eq_right (show i t ≠ i b from fun he ↦ ht (hi he)), mul_zero]
    · simp

theorem idle_energy {L : K → B → Rim G {v} → Fin D} (hL : Distinct L)
    {n : ℕ} (hc : Fintype.card K = D ^ n) [NeZero D]
    (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v ∉ U)
    (z : gaussianGraphSamples G D 2) (ψ : Input B J) :
    energy (net {v} L (scaleAt D n) w U z) ψ = ‖ψ‖ ^ 2 := by
  have hi (k : K) : Function.Injective (fun b ↦ pointIndex v (L k b)) := by
    intro b c he
    have h : (k,b) = (k,c) := hL (point_inj v he)
    exact (Prod.mk.inj h).2
  rw [rows_energy, scale_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [idle_rows U hv _ _ (hi _)]
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne D))), one_mul, Finset.sum_comm]

theorem idle_moment [NeZero D] {L : K → B → Rim G {v} → Fin D} (hL : Distinct L)
    {n : ℕ} (hc : Fintype.card K = D ^ n) (w : V → Fin 2 → ℝ)
    (U : Finset V) (hv : v ∉ U) (r : ℝ) {ψ : Input B J} (hψ : ‖ψ‖ = 1) :
    moment (gaussianGraphLaw G D 2) (net {v} L (scaleAt D n) w U) r ψ = 1 := by
  simp only [moment, idle_energy hL hc w U hv, hψ]
  simp [readoutInverseEnergy]

theorem idle_cost [NeZero D] (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    {L : Records G D {v} T → B → Rim G {v} → Fin D} (hL : Distinct L)
    (hz : ∀ k b, plug (R := {v}) (S := S) (fun _ ↦ 0) (L k b) = L k b)
    (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v ∉ U) (r : ℝ)
    {ψ : Input B J} (hψ : ‖ψ‖ = 1) :
    blockCost {v} S L (scaleAt D (powers G {v} T + (bonds G {v} S).card)) w U r ψ = 1 := by
  rw [spread_cost, point_count G hr hs hd]
  exact idle_moment (spread_distinct hd hL hz) (spread_card G D hr hs hd) w U hv r hψ

theorem idle_average [NeZero D] (hr : Disjoint ({v} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({v} : Finset V) S)
    {L : Records G D {v} T → B → Rim G {v} → Fin D} (hL : Distinct L)
    (hz : ∀ k b, plug (R := {v}) (S := S) (fun _ ↦ 0) (L k b) = L k b)
    (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v ∉ U) (r : ℝ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ψ : X → Input B J} (hψ : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    (∫⁻ x, blockCost {v} S L (scaleAt D (powers G {v} T + (bonds G {v} S).card)) w U r (ψ x) ∂μ) = 1 := by
  refine Eq.trans (lintegral_congr_ae (hψ.mono fun _ he ↦ idle_cost hr hs hd hL hz w U hv r he)) ?_
  simp

end PEPSProofs.ReadoutBorn.SevenBoundary
