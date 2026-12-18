import PEPSProofs.ReadoutDeletionEightDimerCovariance

/-! Coordinate slices of one open edge of an arbitrary purified boundary. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {B R I : Type*} [Fintype B] [Fintype R] [DecidableEq I]

abbrev Input (B R : Type*) := EuclideanSpace ℂ (B × R)

/-- The weight includes the whole purifying register. -/
def part (f : B → I) (i : I) (ψ : Input B R) : Input B R :=
  WithLp.toLp 2 fun z ↦ if f z.1 = i then ψ z else 0

def weight (f : B → I) (ψ : Input B R) (i : I) : ℝ := ‖part f i ψ‖ ^ 2

def slice (f : B → I) (ψ : Input B R) (i : I) : Input B R :=
  ‖part f i ψ‖⁻¹ • part f i ψ

theorem weight_nonneg (f : B → I) (ψ : Input B R) (i : I) : 0 ≤ weight f ψ i :=
  sq_nonneg _

theorem weight_sum [Fintype I] (f : B → I) {ψ : Input B R} (hψ : ‖ψ‖ = 1) :
    ∑ i, weight f ψ i = 1 := by
  rw [← one_pow 2, ← hψ, EuclideanSpace.norm_sq_eq]
  simp only [weight, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single (f z.1)]
  · simp [part]
  · intro i _ hi
    simp [part, Ne.symm hi]
  · simp

theorem slice_unit (f : B → I) (ψ : Input B R) {i : I} (hi : weight f ψ i ≠ 0) :
    ‖slice f ψ i‖ = 1 := by
  have hn : ‖part f i ψ‖ ≠ 0 := fun h ↦ hi (by simp [weight, h])
  rw [slice, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]

theorem slice_scaled (f : B → I) (ψ : Input B R) (i : I) (b : B) (r : R) :
    (Real.sqrt (weight f ψ i) : ℂ) * slice f ψ i (b, r) =
      if f b = i then ψ (b, r) else 0 := by
  have h : Real.sqrt (weight f ψ i) • slice f ψ i = part f i ψ := by
    by_cases hz : part f i ψ = 0
    · simp [slice, hz]
    rw [weight, Real.sqrt_sq (norm_nonneg _), slice, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  simpa only [part, PiLp.toLp_apply, PiLp.smul_apply, Complex.real_smul] using
    congrArg (fun v : Input B R ↦ v (b, r)) h

/-- Labels with a nonzero component in the purifying space. -/
def live (ψ : Input B R) (b : B) : Prop := ∃ r, ψ (b, r) ≠ 0

theorem slice_live (f : B → I) (ψ : Input B R) (i : I) {b : B}
    (h : live (slice f ψ i) b) : f b = i ∧ live ψ b := by
  obtain ⟨r, hr⟩ := h
  by_cases he : f b = i
  · refine ⟨he, r, fun hz ↦ hr ?_⟩
    simp [slice, part, hz]
  · exact (hr (by simp [slice, part, he])).elim

theorem live_exists {ψ : Input B R} (hψ : ‖ψ‖ = 1) : ∃ b, live ψ b := by
  by_contra! he
  have hz : ψ = 0 := by
    ext ⟨b, r⟩
    exact by_contra fun hn ↦ he b ⟨r, hn⟩
  simp [hz] at hψ

theorem slice_bound [Fintype I] (f : B → I) {ψ : Input B R} (hψ : ‖ψ‖ = 1)
    {F : Input B R → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ i, weight f ψ i ≠ 0 → F (slice f ψ i) ≤ K) :
    (∑ i, ENNReal.ofReal (weight f ψ i) * F (slice f ψ i)) ≤ K := by
  calc
    _ ≤ ∑ i, ENNReal.ofReal (weight f ψ i) * K := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : weight f ψ i = 0
      · simp [hi]
      exact mul_le_mul_right (h i hi) _
    _ = K := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ weight_nonneg f ψ i),
        weight_sum f hψ, ENNReal.ofReal_one, one_mul]

/-- Iterate over every open edge. The hypotheses involve one
coordinate at a time and a terminal bound for each deterministic
assignment. There is no uniform bound required for arbitrary mixed
states at an intermediate step. -/
theorem split_all {L : Type*} [Fintype L] [Fintype I]
    (lab : L → B → I) (hinj : ∀ b b', (∀ l, lab l b = lab l b') → b = b')
    (F : Input B R → ℝ≥0∞) (K : ℝ≥0∞)
    (step : ∀ l ψ, ‖ψ‖ = 1 → F ψ ≤
      ∑ i, ENNReal.ofReal (weight (lab l) ψ i) * F (slice (lab l) ψ i))
    (terminal : ∀ ψ, ‖ψ‖ = 1 → ∀ b, (∀ t, live ψ t → t = b) → F ψ ≤ K)
    (ψ : Input B R) (hψ : ‖ψ‖ = 1) : F ψ ≤ K := by
  classical
  suffices ∀ (s : Finset L) (φ : Input B R), ‖φ‖ = 1 →
      (∀ b b', live φ b → live φ b' → (∀ l ∈ s, lab l b = lab l b') → b = b') →
      F φ ≤ K by
    exact this Finset.univ ψ hψ fun b b' _ _ h ↦ hinj b b' (fun l ↦ h l (Finset.mem_univ _))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro φ hφ h
    obtain ⟨b, hb⟩ := live_exists hφ
    exact terminal φ hφ b fun t ht ↦ h t b ht hb (by simp)
  | @insert l s _ ih =>
    intro φ hφ h
    refine (step l φ hφ).trans (slice_bound (lab l) hφ ?_)
    intro i hi
    refine ih _ (slice_unit _ _ hi) ?_
    intro b b' hb hb' he
    obtain ⟨h₁, hu⟩ := slice_live _ _ _ hb
    obtain ⟨h₂, hv⟩ := slice_live _ _ _ hb'
    refine h b b' hu hv fun k hk ↦ ?_
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact h₁.trans h₂.symm
    exact he k hk

end PEPSProofs.ReadoutBorn.SevenBoundary
