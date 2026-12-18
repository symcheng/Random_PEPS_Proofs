import PEPSProofs.CheckerboardSevenOpenProduct

/-! Tensor a fresh bundle with the existing joint purification of the pending legs. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B J O P Q R X I : Type*} [Fintype B] [Fintype O] [Fintype P] [Fintype Q] [Fintype R]
  [DecidableEq I] [MeasurableSpace X] {μ : Measure X}

/-- Pending indices P and their purifying records Q may be correlated with each other. -/
def attach (φ : Input P Q) (v : Input B R) : Input (B × P) (R × Q) :=
  WithLp.toLp 2 fun t ↦ v (t.1.1, t.2.1) * φ (t.1.2, t.2.2)

def hold (φ : Input P Q) (A : X → O → B × P → ℂ) (x : X) (o : O × Q) (b : B) :=
  ∑ p, φ (p, o.2) * A x o.1 (b, p)

theorem attach_norm (φ : Input P Q) (v : Input B R) : ‖attach φ v‖ = ‖v‖ * ‖φ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let e : ((B × P) × (R × Q)) ≃ ((B × R) × (P × Q)) :=
    Equiv.prodProdProdComm B P R Q
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type' (fun b p ↦ ‖v b‖ ^ 2 * ‖φ p‖ ^ 2)]
  rw [← e.sum_comp (fun z ↦ ‖v z.1‖ ^ 2 * ‖φ z.2‖ ^ 2)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    change ‖v (e t).1 * φ (e t).2‖ ^ 2 = _
    rw [norm_mul, mul_pow]

omit [Fintype B] [Fintype P] [Fintype Q] [Fintype R] in
theorem attach_part (φ : Input P Q) (v : Input B R) (f : B → I) (i : I) :
    part (fun t ↦ f t.1) i (attach φ v) = attach φ (part f i v) := by
  ext ⟨⟨b,p⟩,r,q⟩
  simp [part, attach, ite_mul]

theorem attach_weight {φ : Input P Q} (hφ : ‖φ‖ = 1)
    (v : Input B R) (f : B → I) (i : I) :
    weight (fun t ↦ f t.1) (attach φ v) i = weight f v i := by
  rw [weight, attach_part, attach_norm, hφ, mul_one, weight]

theorem attach_slice {φ : Input P Q} (hφ : ‖φ‖ = 1)
    (v : Input B R) (f : B → I) (i : I) :
    slice (fun t ↦ f t.1) (attach φ v) i = attach φ (slice f v i) := by
  rw [slice, attach_part, attach_norm, hφ, mul_one, slice]
  ext t
  simp only [attach, PiLp.toLp_apply, PiLp.smul_apply, Complex.real_smul, mul_assoc]

omit [Fintype B] [Fintype O] [Fintype Q] in
theorem hold_measurable (φ : Input P Q) {A : X → O → B × P → ℂ}
    (hA : ∀ o b, Measurable (fun x ↦ A x o b)) (o : O × Q) (b : B) :
    Measurable (fun x ↦ hold φ A x o b) := by
  exact Finset.measurable_fun_sum _ fun p _ ↦ measurable_const.mul (hA o.1 (b,p))

omit [MeasurableSpace X] in
theorem hold_energy (φ : Input P Q) (A : X → O → B × P → ℂ) (x : X) (v : Input B R) :
    energy (hold φ A x) v = energy (A x) (attach φ v) := by
  rw [energy_eq, energy_eq]
  simp only [Fintype.sum_prod_type, hold, attach, PiLp.toLp_apply, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun o _ ↦ Finset.sum_comm

theorem hold_moment (φ : Input P Q) (A : X → O → B × P → ℂ) (r : ℝ) (v : Input B R) :
    moment μ (hold φ A) r v = moment μ A r (attach φ v) := by
  unfold moment
  simp_rw [hold_energy]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {K : Type*} [Fintype K]

/-- No restriction here on the number of old legs meeting a new endpoint. -/
theorem hold_split [NeZero D] {φ : Input P Q} (hφ : ‖φ‖ = 1)
    (e : c.BoundaryEdge) (L : K → B × P → c.BoundaryEdge → Fin D)
    (f : B → Fin D) (hl : ∀ k b p, L k (b,p) e = f b)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) {r : ℝ} (hr : 1 ≤ r)
    (v : Input B R) (hv : ‖v‖ = 1) :
    moment (gaussianGraphLaw G D 2) (hold φ (kernel c L s w U)) r v ≤
      ∑ i, ENNReal.ofReal (weight f v i) *
        moment (gaussianGraphLaw G D 2) (hold φ (kernel c L s w U)) r (slice f v i) := by
  have he : ‖attach φ v‖ = 1 := by rw [attach_norm, hv, hφ, one_mul]
  have h := split_edge e L (fun t ↦ f t.1) (fun k t ↦ hl k t.1 t.2) s w U he hr
  simp only [hold_moment]
  simpa only [attach_weight hφ, attach_slice hφ] using h

end PEPSProofs.ReadoutBorn.SevenBoundary
