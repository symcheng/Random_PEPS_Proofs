import PEPSProofs.CheckerboardDirectDecay
import PEPSProofs.CheckerboardInterpolation
import PEPSProofs.ReadoutDeletionWideStep

/-! Sum exterior components of the direct comparison on the torus.
The polygon series estimate is a separate certificate. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)

variable {D L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem exterior_sum {x t F ρ : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hF : 1 ≤ F)
    (tail : DenseBathTail x t F ρ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)], N ≤ n →
        ∀ (v : TorusVertex n n) (R : ℕ),
          ∑ S ∈ exteriorRootComponents (torusGraph n n) (torusPrefixBall v R) v,
            F ^ ((S.card : ℝ) / n) * x ^ S.card *
              t ^ supportBoundaryCount (torusGraph n n) S ≤ C * ρ ^ R := by
  obtain ⟨N, C, hC, hb⟩ := tail
  refine ⟨N, C, hC, ?_⟩
  intro n _ _ _ hn v R
  have h₀ := zero_le_one.trans hF
  let f (S : Finset (TorusVertex n n)) :=
    F ^ ((S.card : ℝ) / n) * x ^ S.card * t ^ supportBoundaryCount (torusGraph n n) S
  refine (readoutExterior_sum_le_rooted_torus_sum v R f (fun _ ↦ by unfold f; positivity)).trans ?_
  refine le_trans ?_ (hb n v R (Finset.Icc (R + 2) (Fintype.card (TorusVertex n n))) hn ?_)
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun S _ ↦ ?_
    simp only [f, S.property.2.1, le_refl]
  intro i hi
  exact le_trans (by omega : R ≤ R + 2) (Finset.mem_Icc.mp hi).1

def moment (D : ℕ) (H : Finset TV) (y : H → Fin 2) (v : TV) (R : ℕ) (a : Fin 2)
    (s : ℝ) (S : Finset TV) :=
  ∫⁻ z, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows z) 0 (history H y)
      (torusPrefixBall v R) S v a) ^ s *
    ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H Finset.univ y) ^ (1 - s)
      ∂gaussianGraphLaw Γ D 2

omit [Fact (2 < L)] in
theorem sum_price {C ρ M x t F : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (ht : 0 ≤ t) (hF : 1 ≤ F)
    (v : TV) (R : ℕ) (f : Finset TV → ℝ≥0∞) (Z : ℝ≥0∞)
    (hp : ∀ S ∈ exteriorRootComponents Γ (torusPrefixBall v R) v,
      f S ≤ Z * ENNReal.ofReal (M * (F ^ ((S.card : ℝ) / L) * x ^ S.card *
        t ^ supportBoundaryCount Γ S)))
    (h : ∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v R) v,
      F ^ ((S.card : ℝ) / L) * x ^ S.card * t ^ supportBoundaryCount Γ S ≤ C * ρ ^ R) :
    ∑ S ∈ exteriorRootComponents Γ (torusPrefixBall v R) v, f S ≤
      Z * ENNReal.ofReal (M * (C * ρ ^ R)) := by
  have h₀ := zero_le_one.trans hF
  refine (Finset.sum_le_sum hp).trans ?_
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← Finset.mul_sum]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hM)) _

set_option maxHeartbeats 600000 in
/-- The surviving components have exponentially small total expected
weight, with one constant working for every history and every radius. -/
theorem summed (hD : 10 ≤ D)
    (hp : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (46 / 125 : ℝ) ^ (2 * k + 4)))
    (hG : elementaryPolygonSeries (46 / 125) ≤ 469 / 10000) :
    ∃ (s ρ C : ℝ) (N : ℕ), 0 < s ∧ s < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)], N ≤ n →
      ∀ (H : Finset (TorusVertex n n)) (y : H → Fin 2) (v : TorusVertex n n),
        v ∉ H → (∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(torusGraph n n).Adj x z) →
        ∀ (R : ℕ) (a : Fin 2),
          ∑ S ∈ exteriorRootComponents (torusGraph n n) (torusPrefixBall v R) v,
            moment D H y v R a s S ≤ ENNReal.ofReal (C * ρ ^ R) := by
  obtain ⟨s, hs, hs₁, hx, hi, ht, hu⟩ := uniform
  obtain ⟨_, hx₀, ht₀, hm⟩ := positive hD s
  let ρ : ℝ := 19999 / 20000
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ₁ : ρ < 1 := by norm_num [ρ]
  have tail := CheckerboardProfile.mixed_tail_of_caps hp hG hx₀.le ht₀.le hi
    (by norm_num [ρ] : 9999 / 10000 < ρ) hρ₁ hx (ht D hD) caps_mix
  obtain ⟨N, C, hC, hb⟩ := exterior_sum hx₀.le ht₀.le hi tail
  let l := 2 / (2 - s)
  let Z := rootCost 2 s ^ (1 / l)
  have hl : 0 < l := (denseBath_holder_bounds hs₁.le).1
  have hZ : Z ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (rootCost_ne_top 2 hs₁)
  refine ⟨s, ρ, (Z.toReal + 1) * (prefactor s * C), N, hs, hs₁, hρ, hρ₁, by positivity, ?_⟩
  intro n _ _ _ hn H y v hf hK R a
  refine le_trans (sum_price hm.le hx₀.le ht₀.le hi v R (moment D H y v R a s) Z ?_
    (hb n hn v R)) ?_
  · intro S hS
    obtain ⟨hv, _, hout⟩ := (mem_exteriorRootComponents _ _ _ _).mp hS
    exact hu D hD n H (insert v H) y (Finset.subset_insert _ _) hK _ S v hv
      (Finset.mem_insert_self _ _) hf hout (connected_of_mem_exteriorRootComponents _ hS) a
  rw [mul_assoc (Z.toReal + 1), mul_assoc (prefactor s), ENNReal.ofReal_mul (by positivity : 0 ≤ Z.toReal + 1)]
  refine mul_le_mul' ?_ le_rfl
  exact (ENNReal.ofReal_toReal hZ).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end PEPSProofs.ReadoutBorn.CheckerboardDirect
