import PEPSProofs.CheckerboardSevenBondReport
import PEPSProofs.CheckerboardDirectReport

/-! Sharp frozen-history error with the exact binary prefactor. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph)

variable {D L : ℕ} [NeZero D] [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem frozen_identity (A : SiteRows Γ D 2) (H : Finset TV) (y : H → Fin 2)
    (v : TV) (hv : v ∉ H) (B : Finset TV) (hvB : v ∈ B)
    (hp : ∀ h U, 0 < contraction A 0 h U) :
    let F := contraction A 0 (history H y)
    2 * ((2 : ℝ) ^ H.card * checkerboardFrozenHistoryError A H y v B) =
      |∑ S ∈ exteriorRootComponents Γ B v, (markedActivity A (history H y) B S v 0).re *
        (F (exterior S) * F (B ∩ exterior S))| /
        (contraction A 0 (fun _ ↦ none) Finset.univ * F B) := by
  intro F
  rw [(CheckerboardDirect.frozen_le A H y v hv B hp).2,
    sharp_binary_weighted_conditionalReport_difference A (NeZero.ne D) H y v 0 B
      (hp _ _) (hp _ _) (hp _ _), determinant_exterior A (history H y) B v hvB 0]
  rw [mul_assoc (_ ^ (H.card + 1)), pow_succ, mul_comm (_ ^ H.card) (2 : ℝ),
    ← mul_assoc 2, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

def contribution (A : SiteRows Γ D 2) (H : Finset TV) (y : H → Fin 2)
    (v : TV) (B S : Finset TV) : ℝ :=
  let F := contraction A 0 (history H y)
  |(markedActivity A (history H y) B S v 0).re| * (F (exterior S) * F (B ∩ exterior S)) /
    (contraction A 0 (fun _ ↦ none) Finset.univ * F B)

theorem frozen_bound (A : SiteRows Γ D 2) (H : Finset TV) (y : H → Fin 2)
    (v : TV) (hv : v ∉ H) (B : Finset TV) (hvB : v ∈ B)
    (hp : ∀ h U, 0 < contraction A 0 h U) :
    2 * ((2 : ℝ) ^ H.card * checkerboardFrozenHistoryError A H y v B) ≤
      ∑ S ∈ exteriorRootComponents Γ B v, contribution A H y v B S := by
  rw [frozen_identity A H y v hv B hvB hp]
  unfold contribution
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (mul_pos (hp _ _) (hp _ _)).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [abs_mul, abs_of_pos (mul_pos (hp _ _) (hp _ _))]

theorem contribution_ratios (A : SiteRows Γ D 2) (H : Finset TV) (y : H → Fin 2)
    (v : TV) (B S : Finset TV) (hp : ∀ h U, 0 < contraction A 0 h U) :
    let F := contraction A 0 (history H y)
    let T := contraction A 0 (fun _ ↦ none)
    let X := exterior S
    contribution A H y v B S =
      bornTiltWeight A H X y * (|(markedActivity A (history H y) B S v 0).re| *
        ((F (B ∩ X) / F B) * (T X / T Finset.univ))) := by
  intro F T X
  have hX : 0 < T X := hp _ _
  have htilt : bornTiltWeight A H X y = F X / T X := by
    unfold F T
    rw [bornTiltWeight, contraction_sharp_eq_bornDefect, contraction_empty_history]
  rw [htilt, contribution]
  change _ * (F X * F (B ∩ X)) / (T Finset.univ * F B) = _
  field_simp

end PEPSProofs.ReadoutBorn.CheckerboardSeven
