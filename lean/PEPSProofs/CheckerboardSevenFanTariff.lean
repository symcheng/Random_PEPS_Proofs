import PEPSProofs.CheckerboardSevenFanStep
import PEPSProofs.CheckerboardSevenFanPair
import PEPSProofs.CheckerboardSevenFanNative

/-! The actual cut inequality after inserting the white and dimer costs. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : FrontierFive.Cut G} {K P Q J H : Type*}
  [Fintype K] [Fintype P] [Fintype Q] [Fintype J] [Fintype H] {n : ℕ}

attribute [local instance] looseIndices

open SevenDimerCertificate (dimerBlock)

theorem white_step (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) (j : Fin 3) (e : Loose S 7 × J ≃ Fin (rest j)) :
    sendingMoment S F φ s w U (8 / 3) (white j) e ≤
      price (whiteBlock j) 0 * nextMoment S F φ s w U (8 / 3) := by
  exact (send_step S F φ s w U hφ (by norm_num : (1 : ℝ) ≤ 8 / 3) (white j) e).trans
    (mul_le_mul_left (white_price j) _)

theorem ensemble_step (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (W : X → Sender 7 n H) (hm : Measurable (fun x ↦ cost (W x) r))
    (e : Loose S 7 × J ≃ H) :
    (∫⁻ x, sendingMoment S F φ s w U r (W x) e ∂ν) ≤
      (∫⁻ x, cost (W x) r ∂ν) * nextMoment S F φ s w U r := by
  rw [← lintegral_mul_const _ hm]
  exact lintegral_mono fun x ↦ send_step S F φ s w U hφ hr (W x) e

theorem bare_step (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) (i j : Fin 3)
    (e : Loose S 7 × J ≃ Fin (dimerBlock i j).rows × Fin (width j)) :
    (∫⁻ x, sendingMoment S F φ s w U (8 / 3) (bare i j x) e
      ∂law (Fin (dimerBlock i j).rows × Fin 7)) ≤
      price (dimerBlock i j) 0 * nextMoment S F φ s w U (8 / 3) := by
  exact (ensemble_step S F φ s w U hφ (by norm_num) _ _ (bare_measurable i j) e).trans
    (mul_le_mul_left (bare_price i j) _)

theorem one_step (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1)
    {a b m : ℕ} (u : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (ha : 0 < a) (hb : 0 < b) (e : Loose S 7 × J ≃ (Fin a × Fin 2) × Fin m) :
    (∫⁻ t, sendingMoment S F φ s w U (8 / 3) (fed u a b linkMatrix t) e
      ∂arrivals (law (Leg 7)) (Fin 7) a) ≤
      TracedDimer.dimerMoment a b 1 * nextMoment S F φ s w U (8 / 3) := by
  rw [← one_cost u h ha hb]
  exact ensemble_step S F φ s w U hφ (by norm_num) _ _
    (measurable_fed u h measurable_linkMatrix a _) e

theorem two_step (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1)
    {a b m : ℕ} (u : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (ha : 0 < a) (hb : 0 < b) (e : Loose S 7 × J ≃ (Fin a × Fin 2 × Fin 2) × Fin m) :
    (∫⁻ t, sendingMoment S F φ s w U (8 / 3) (fed u a b twoLinks t) e
      ∂arrivals ((law (Leg 7)).prod (law (Leg 7))) (Fin 7 × Fin 7) a) ≤
      TracedDimer.dimerMoment a b 2 * nextMoment S F φ s w U (8 / 3) := by
  rw [← two_cost u h ha hb]
  exact ensemble_step S F φ s w U hφ (by norm_num) _ _
    (measurable_fed u h measurable_twoLinks a _) e

theorem zero_step (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1)
    {a b m : ℕ} (u : Fin 7 × Fin m ≃ Fin n) (h : Leg 7 × Fin m ≃ Fin b)
    (ha : 0 < a) (hb : 0 < b) (e : Loose S 7 × J ≃ Fin a × Fin m) :
    (∫⁻ x, sendingMoment S F φ s w U (8 / 3) (wide u a b (partner x)) e
      ∂law (Fin a × Fin 7)) ≤
      TracedDimer.dimerMoment a b 0 * nextMoment S F φ s w U (8 / 3) := by
  rw [TracedDimer.dimerMoment, readoutDimerDimensionMoment_eq_frobenius ha hb
    (by decide) (by norm_num), ← pair_cost ha hb (by norm_num) u h]
  exact ensemble_step S F φ s w U hφ (by norm_num) _ _
    (measurable_wide_cost measurable_partner u h a _) e

/-- Previously accumulated scalar weights may be correlated with all *other*
pending legs. The consumed inputs are sampled independently in ν. -/
theorem ensemble_pending {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) (ν : Measure X) (S : Finset c.BoundaryEdge)
    (F : K → Fin 7 → P → c.BoundaryEdge → Fin 7) {φ : Y → Input P Q}
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hm : Measurable φ) (hφ : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (g : Y → ℝ≥0∞) (hg : Measurable g) {r : ℝ} (hr : 1 ≤ r)
    (W : X → Sender 7 n H) (hW : Measurable (fun x ↦ cost (W x) r))
    (e : Loose S 7 × J ≃ H) :
    (∫⁻ z, g z * (∫⁻ x, sendingMoment S F (φ z) s w U r (W x) e ∂ν) ∂μ) ≤
      (∫⁻ x, cost (W x) r ∂ν) * ∫⁻ t, g t.1 * moment (gaussianGraphLaw G 7 2)
        (kernel c (reduced S F) s w U) r (attach (φ t.1) (link t.2)) ∂μ.prod (law (Leg 7)) := by
  have hmeas : Measurable (fun z ↦ nextMoment S F (φ z) s w U r) :=
    ((measurable_moment (kernel_measurable (reduced S F) s w U) r).comp
      (attach_joint hm)).lintegral_prod_right'
  have ht : Measurable (fun z ↦ g z * nextMoment S F (φ z) s w U r) := hg.mul hmeas
  rw [next_weighted S F s w U hm g hg, ← lintegral_const_mul _ ht]
  refine lintegral_mono_ae (hφ.mono fun z hz ↦ ?_)
  exact (mul_le_mul_right (ensemble_step S F (φ z) s w U hz hr ν W hW e) _).trans_eq
    (mul_left_comm _ _ _)

end PEPSProofs.ReadoutBorn.SevenBoundary
