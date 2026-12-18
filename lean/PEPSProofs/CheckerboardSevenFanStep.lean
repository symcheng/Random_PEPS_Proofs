import PEPSProofs.CheckerboardSevenFanDonor

/-! The next graph receives an independent input and keeps a unit joint purification. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {K P Q J H : Type*}
  [Fintype K] [Fintype P] [Fintype Q] [Fintype J] [Fintype H] {n : ℕ}

attribute [local instance] looseIndices

/-- Fix precisely the loose outgoing labels. The marked coordinate stays variable. -/
def reduced [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D)
    (k : K) (t : Fin D × P) :=
  overlay S F k ((fun _ ↦ 0, t.1), t.2)

def nextMoment [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :=
  ∫⁻ y, moment (gaussianGraphLaw G D 2) (kernel c (reduced S F) s w U) r
    (attach φ (link y)) ∂law (Leg D)

theorem next_eq [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    delivered (gaussianGraphLaw G D 2) (frontier S F φ s w U) r (fun _ ↦ 0) =
      nextMoment S F φ s w U r := by
  exact delivered_pending (kernel_measurable (overlay S F) s w U) φ (fun _ ↦ 0) r

theorem next_measurable [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    Measurable (fun y ↦ moment (gaussianGraphLaw G D 2) (kernel c (reduced S F) s w U) r
      (attach φ (link y))) := by
  exact (measurable_moment (kernel_measurable (reduced S F) s w U) r).comp (measurable_attach φ)

def sendingMoment (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ)
    (W : Sender D n H) (e : Loose S D × J ≃ H) :=
  ∫⁻ x, W.weight (dataGram x) * moment (gaussianGraphLaw G D 2)
    (kernel c (overlay S F) s w U) r (attach φ (spin 1 (sending W e x)))
      ∂law (Fin n × Leg D)

theorem send_step [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) (φ : Input P Q)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    (W : Sender D n H) (e : Loose S D × J ≃ H) :
    sendingMoment S F φ s w U r W e ≤ cost W r * nextMoment S F φ s w U r := by
  exact (attached_send S F φ s w U hφ hr W e).trans_eq
    (congrArg (cost W r * ·) (next_eq S F φ s w U r))

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem attach_joint {φ : Y → Input P Q} (hm : Measurable φ) :
    Measurable (fun t : Y × Sample (Leg D) ↦ attach (φ t.1) (link t.2)) := by
  unfold attach
  apply (PiLp.continuous_toLp 2 (fun _ : (Fin D × P) × (Fin 2 × Q) ↦ ℂ)).measurable.comp
  refine Measurable.of_eval fun t ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin D × Fin 2 ↦ ℂ)
    (t.1.1,t.2.1)).measurable.comp (measurable_link.comp measurable_snd)).mul
    ((PiLp.continuous_apply 2 (fun _ : P × Q ↦ ℂ)
      (t.1.2,t.2.2)).measurable.comp (hm.comp measurable_fst))

theorem advance_unit {φ : Y → Input P Q} (hφ : ∀ᵐ z ∂ν, ‖φ z‖ = 1) (hD : 0 < D) :
    ∀ᵐ t ∂ν.prod (law (Leg D)), ‖attach (φ t.1) (link t.2)‖ = 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφ,
    Measure.quasiMeasurePreserving_snd.ae (link_unit hD)] with t ht hu
  rw [attach_norm, ht, hu, one_mul]

theorem next_weighted [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) {φ : Y → Input P Q}
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hφ : Measurable φ) (g : Y → ℝ≥0∞) (hg : Measurable g) (r : ℝ) :
    (∫⁻ t, g t.1 * moment (gaussianGraphLaw G D 2) (kernel c (reduced S F) s w U) r
      (attach (φ t.1) (link t.2)) ∂ν.prod (law (Leg D))) =
      ∫⁻ z, g z * nextMoment S F (φ z) s w U r ∂ν := by
  have hm := measurable_moment (μ := gaussianGraphLaw G D 2) (R := Fin 2 × Q)
    (kernel_measurable (reduced S F) s w U) r
  have hj := (hg.comp measurable_fst).mul (hm.comp (attach_joint hφ))
  refine (lintegral_prod _ hj.aemeasurable).trans ?_
  exact lintegral_congr fun z ↦ lintegral_const_mul (μ := law (Leg D)) (g z)
    (next_measurable S F (φ z) s w U r)

/-- All earlier pending inputs and their nonnegative scalar weight can depend on
the same variable z. The enlarged input lives on the product with a fresh Gaussian. -/
theorem send_pending [NeZero D] (S : Finset c.BoundaryEdge)
    (F : K → Fin D → P → c.BoundaryEdge → Fin D) {φ : Y → Input P Q}
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (hm : Measurable φ) (hφ : ∀ᵐ z ∂ν, ‖φ z‖ = 1)
    (g : Y → ℝ≥0∞) (hg : Measurable g) {r : ℝ} (hr : 1 ≤ r)
    (W : Sender D n H) (e : Loose S D × J ≃ H) :
    (∫⁻ z, g z * sendingMoment S F (φ z) s w U r W e ∂ν) ≤
      cost W r * ∫⁻ t, g t.1 * moment (gaussianGraphLaw G D 2)
        (kernel c (reduced S F) s w U) r (attach (φ t.1) (link t.2)) ∂ν.prod (law (Leg D)) := by
  have hmeas : Measurable (fun z ↦ nextMoment S F (φ z) s w U r) :=
    ((measurable_moment (kernel_measurable (reduced S F) s w U) r).comp
      (attach_joint hm)).lintegral_prod_right'
  have hm' : Measurable (fun z ↦ g z * nextMoment S F (φ z) s w U r) := hg.mul hmeas
  rw [next_weighted S F s w U hm g hg, ← lintegral_const_mul _ hm']
  refine lintegral_mono_ae (hφ.mono fun z hz ↦ ?_)
  exact (mul_le_mul_right (send_step S F (φ z) s w U hz hr W e) _).trans_eq (mul_left_comm _ _ _)

end PEPSProofs.ReadoutBorn.SevenBoundary
