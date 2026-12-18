import PEPSProofs.ReadoutWickEightRows

/-! Weighted elimination of the eight-copy spin sum on a rooted support. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Split the two endpoint gauge factors out of an internal bond. -/
def wickEightGaugeEdge (d : ℝ) (f : WickEightSpin → ℝ) (s t : WickEightSpin) : ℝ :=
  wickSpinEdgeWeight d s t / (f s * f t)

/-- Each vertex of the original square torus has four incident bonds. -/
def wickEightGaugeSite (f : WickEightSpin → ℝ) (s : WickEightSpin) : ℝ :=
  wickEightExtractedWeight s * f s ^ 4

theorem wickEightGaugeEdge_comm (d : ℝ) (f : WickEightSpin → ℝ) (s t : WickEightSpin) :
    wickEightGaugeEdge d f s t = wickEightGaugeEdge d f t s := by
  simp only [wickEightGaugeEdge, wickSpinEdgeWeight, wickSpinDistance_comm_of_perms s t,
    mul_comm (f s) (f t)]

theorem wickEightGaugeSite_nonneg (f : WickEightSpin → ℝ) (s : WickEightSpin) :
    0 ≤ wickEightGaugeSite f s := by
  unfold wickEightGaugeSite wickEightExtractedWeight
  positivity

theorem wickEightGaugeEdge_nonneg {d : ℝ} (hd : 0 ≤ d) (f : WickEightSpin → ℝ)
    (hf : ∀ s, 0 < f s) (s t : WickEightSpin) : 0 ≤ wickEightGaugeEdge d f s t :=
  div_nonneg (wickSpinEdgeWeight_nonneg hd s t) (mul_nonneg (hf s).le (hf t).le)

/-- The gauge-normalized row has a bound independent of the assigned spins. -/
theorem wickEightNormalizedRow_le {A : Type*} [DecidableEq A] (P : Finset A)
    {d c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) (f : WickEightSpin → ℝ) (hf : ∀ σ, 0 < f σ)
    (h₁ : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 1 a ≤ c₁ * f a)
    (h₂ : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 2 a ≤ c₂ * f a ^ 2)
    (σ : A → WickEightSpin) (hσ : ∀ x ∈ P, σ x ∈ wickEightSpinStates)
    (hpos : 0 < P.card) (hle : P.card ≤ 2) :
    (∑ τ ∈ wickEightSpinStates, wickEightGaugeSite f τ * ∏ x ∈ P, wickEightGaugeEdge d f (σ x) τ) ≤
      if P.card = 1 then c₁ else c₂ := by
  have hden : 0 < ∏ x ∈ P, f (σ x) := Finset.prod_pos fun x _ ↦ hf (σ x)
  have hterm (τ : WickEightSpin) :
      wickEightGaugeSite f τ * (∏ x ∈ P, wickEightGaugeEdge d f (σ x) τ) =
        (wickEightExtractedWeight τ * f τ ^ (4 - P.card) *
          ∏ x ∈ P, wickSpinEdgeWeight d (σ x) τ) / (∏ x ∈ P, f (σ x)) := by
    unfold wickEightGaugeSite wickEightGaugeEdge
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    have hpow : f τ ^ 4 = f τ ^ (4 - P.card) * f τ ^ P.card := by
      rw [← pow_add, show 4 - P.card + P.card = 4 by omega]
    rw [hpow]
    field_simp [(hf τ).ne', hden.ne']
  simp_rw [hterm]
  rw [← Finset.sum_div, div_le_iff₀ hden]
  exact wickEightPredecessorSum_le P hc₂ f (fun s _ ↦ (hf s).le) h₁ h₂ σ hσ hpos hle

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Spin partition sum after reassigning the four gauge factors at each vertex. -/
def wickEightGaugeSum (d : ℝ) (f : WickEightSpin → ℝ) (S : Finset V) : ℝ :=
  supportSpinSum G (fun _ ↦ wickEightSpinStates) (wickEightGaugeEdge d f)
    (fun _ ↦ wickEightGaugeSite f) S

/-- Summing an entire rooted support pays the one- or two-predecessor row cap
exactly once per nonroot vertex. The root keeps its finite site mass. -/
theorem wickEightGaugeSum_le {S : Finset V} {r : V} {k : ℕ} (hp : RootedPeeling G r S k)
    {d c₁ c₂ : ℝ} (hd : 0 ≤ d) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (f : WickEightSpin → ℝ) (hf : ∀ σ, 0 < f σ)
    (h₁ : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 1 a ≤ c₁ * f a)
    (h₂ : ∀ a ∈ wickEightSpinStates, wickEightGaugeRow d f 2 a ≤ c₂ * f a ^ 2) :
    wickEightGaugeSum G d f S ≤ (∑ τ ∈ wickEightSpinStates, wickEightGaugeSite f τ) *
      c₁ ^ k * c₂ ^ (S.card - 1 - k) := by
  have hInsert (T : Finset V) {v : V} (hv : v ∉ T) :=
    supportSpinSum_insert G (fun _ ↦ wickEightSpinStates) (wickEightGaugeEdge d f)
      (wickEightGaugeEdge_comm d f) (fun _ ↦ wickEightGaugeSite f) T hv
  induction hp with
  | root =>
    rw [show ({r} : Finset V) = insert r ∅ by simp, wickEightGaugeSum, hInsert ∅ (by simp)]
    simp [supportEdgeProduct]
  | @append T a v hp hv hpos hle ih =>
    obtain ⟨hr, ha⟩ := rootedPeeling_root_card G hp
    have hT : 0 < T.card := Finset.card_pos.mpr ⟨r, hr⟩
    let cap := if supportDegree G T v = 1 then c₁ else c₂
    have hcap : 0 ≤ cap := by unfold cap; split <;> assumption
    have hstep : wickEightGaugeSum G d f (insert v T) ≤ wickEightGaugeSum G d f T * cap := by
      unfold wickEightGaugeSum
      rw [hInsert T hv, supportSpinSum, Finset.sum_mul]
      refine Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left ?_ ?_
      · exact wickEightNormalizedRow_le (T.filter (G.Adj v)) hc₂ f hf h₁ h₂ (spinAt T σ)
          (fun x hx ↦ by
            have hxT := (Finset.mem_filter.mp hx).1
            simpa only [spinAt, dite_eq_left hxT] using Finset.mem_pi.mp hσ x hxT) hpos hle
      · exact mul_nonneg (Finset.prod_nonneg fun x _ ↦ wickEightGaugeSite_nonneg f _)
          (supportEdgeProduct_nonneg G _ T fun x _ y _ ↦ wickEightGaugeEdge_nonneg hd f hf _ _)
    refine hstep.trans ((mul_le_mul_of_nonneg_right ih hcap).trans_eq ?_)
    rw [Finset.card_insert_of_notMem hv]
    by_cases hone : supportDegree G T v = 1
    · simp only [cap, hone, ite_true]
      rw [show T.card + 1 - 1 - (a + 1) = T.card - 1 - a by omega, pow_succ c₁]
      ring
    · simp only [cap, hone, ite_false, add_zero]
      rw [show T.card + 1 - 1 - a = T.card - 1 - a + 1 by omega, pow_succ c₂, mul_assoc]

end PEPSProofs.ReadoutBorn
