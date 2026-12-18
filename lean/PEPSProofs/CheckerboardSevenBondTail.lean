import PEPSProofs.CheckerboardSevenBondCuts

/-! Sum the D=7 exterior error, uniformly in the torus size, the phase and
the stopped history. All remaining analytic and finite inputs are explicit. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- Strip scores may depend on the phase. A single seam bound must work
for both colors and all sizes where the algorithm uses a proper ball. -/
def ShapeChecks (H : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l] [Fact (1 < l)] [Fact (2 < l)], 100 ≤ l →
    ∀ (he : 2 ∣ l) (phase : ZMod 2),
    ∃ f : Strips l, StripCount f H ∧ WindowBudget he phase f

theorem shape_sum (hp : PolygonSeriesBound) {H : ℝ} (hH : 1 ≤ H) (hh : ShapeChecks H)
    (K : ℝ) (he : 2 ∣ L) (phase : ZMod 2) (v : TV) (r : ℕ) (hr : checkerboardUseBall L r) :
    (∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v, shapePrice K he phase S) ≤
      front K * ∑ n ∈ Finset.Icc (r + 2) (L * L), contourPrefactor n *
        (base * (winding * lawSeam H) ^ ((L : ℝ)⁻¹)) ^ n := by
  obtain ⟨f, hf, hw⟩ := hh L hr.1 he phase
  refine (readoutExterior_sum_le_rooted_torus_sum v r (shapePrice K he phase)
    (fun S ↦ (shape_pos K he phase S).le)).trans ?_
  rw [show Fintype.card TV = L * L by simp [TorusVertex], Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn ↦ shape_size hp hH hf hw K v n
    ((by omega : 2 ≤ r + 2).trans (Finset.mem_Icc.mp hn).1)

theorem momentTail_uniform (hp : PolygonSeriesBound) {H K : ℝ}
    (hH : 1 ≤ H) (hh : ShapeChecks H) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)]
      (he : 2 ∣ n) (phase : ZMod 2) (r : ℕ), checkerboardUseBall n r →
      ∀ (P : Finset (TorusVertex n n)) (y : P → Fin 2) (v : TorusVertex n n),
        (↑P : Set _) ⊆ {x | checkerboardSevenBlack he phase x = true} →
        checkerboardSevenBlack he phase v = true → v ∉ P →
        MomentTail he phase (history P y) (torusPrefixBall v r) v
          (C * Real.exp (-(1 / 2000)) ^ r) := by
  obtain ⟨D, hD, ht⟩ := BiasConstant.uniform_tail tail_rates.1 tail_rates.2.1 tail_rates.2.2
    (one_le_mul_of_one_le_of_one_le winding_one (lawSeam_one hH))
  have hk := front_pos K
  refine ⟨front K * D / 2, by positivity, ?_⟩
  intro n _ _ _ he phase r hr P y v hP hb hn
  apply momentTail_of_sum hc he phase hr P y v hP hb hn
  refine (shape_sum hp hH hh K he phase v r hr).trans ?_
  have h := (ht n (r + 2) (NeZero.pos n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Real.exp_pos _).le tail_rates.2.2.le
      (by omega : r ≤ r + 2)) hD.le)
  exact (mul_le_mul_of_nonneg_left h hk.le).trans_eq (by ring)

/-- Conditional reduction for the binary D=7 row, including adaptive
transcripts. The four inputs do not assume an exterior sum or a tail. -/
theorem joint_of_checks (hs : SpinChecks) (hp : PolygonSeriesBound) {H K : ℝ}
    (hH : 1 ≤ H) (hh : ShapeChecks H) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  obtain ⟨C, hC, ht⟩ := momentTail_uniform hp hH hh hc
  exact ⟨C, hC, joint_of_spin_and_tail hs hC (by norm_num : (0 : ℝ) < 1 / 2000) ht⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven
