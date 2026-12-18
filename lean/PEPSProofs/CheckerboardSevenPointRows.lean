import PEPSProofs.CheckerboardSevenPointRim

/-! Sharp observations use one physical Gaussian row. Unobserved active vertices use both. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

def rowCount (q : Option (Fin 2)) : ℕ := q.elim 2 (fun _ ↦ 1)

def pickRow : (q : Option (Fin 2)) → Fin (rowCount q) ↪ Fin 2
  | none => Function.Embedding.refl _
  | some p => ⟨fun _ ↦ p, fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩

theorem rows_pos (q : Option (Fin 2)) : 0 < rowCount q := by
  cases q <;> simp [rowCount]

omit [Fintype V] [LinearOrder V] in
theorem sum_picked (h : V → Option (Fin 2)) (v : V) (f : Fin 2 → ℝ) :
    (∑ p, effectWeight 0 h v p * f p) =
      (∑ i, f (pickRow (h v) i)) / (rowCount (h v) : ℝ) := by
  unfold effectWeight
  cases h v with
  | none =>
    change (∑ p, (1 / 2 : ℝ) * f p) = (∑ p, f p) / ((2 : ℕ) : ℝ)
    rw [← Finset.mul_sum]
    push_cast
    ring
  | some p =>
    change (∑ j, flipWeight 0 p j * f j) = (∑ _ : Fin 1, f p) / ((1 : ℕ) : ℝ)
    simp [flipWeight]

theorem active_field (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v ∈ U)
    (A : SiteRows G D 2) (i : SiteIndex G D v) (p : Fin 2) :
    physicalField (weightedRows A w) U v i (.inl p) =
      (Real.sqrt (w v p) : ℂ) * A v p i := by
  simp only [physicalField, partialAmplitude, hv, ite_true, weightedRows,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_mul]
  push_cast
  field_simp

theorem active_square (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U)
    (A : SiteRows G D 2) (i : B → SiteIndex G D v) (c : B → ℂ) (p : Fin 2) :
    ‖∑ b, c b * physicalField (weightedRows A (effectWeight 0 h)) U v (i b) (.inl p)‖ ^ 2 =
      effectWeight 0 h v p * ‖∑ b, c b * A v p (i b)‖ ^ 2 := by
  have hn := effectWeight_nonneg le_rfl zero_le_one h v p
  simp_rw [active_field _ _ hv, mul_left_comm (c _), ← Finset.mul_sum]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn]

theorem active_rows (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U)
    (A : SiteRows G D 2) (i : B → SiteIndex G D v) (c : B → ℂ) :
    (∑ o, ‖∑ b, c b * physicalField (weightedRows A (effectWeight 0 h)) U v (i b) o‖ ^ 2) =
      (∑ p, ‖∑ b, c b * A v (pickRow (h v) p) (i b)‖ ^ 2) / (rowCount (h v) : ℝ) := by
  rw [Fintype.sum_sum_type]
  have hz (b : B) (k : SiteIndex G D v) :
      physicalField (weightedRows A (effectWeight 0 h)) U v (i b) (.inr k) = 0 := by
    simp [physicalField, partialAmplitude, hv]
  simp only [hz, mul_zero, Finset.sum_const_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, active_square h U hv A i c]
  exact sum_picked h v (fun p ↦ ‖∑ b, c b * A v p (i b)‖ ^ 2)

end PEPSProofs.ReadoutBorn.SevenBoundary
