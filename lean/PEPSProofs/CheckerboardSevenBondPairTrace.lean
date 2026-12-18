import PEPSProofs.CheckerboardSevenBondResidual
import PEPSProofs.CheckerboardSevenDimerEndpoints

/-! Eight of the nine no-gift full-trace dimers split into two explicit singleton cuts. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}

def tracePairCost := ENNReal.ofReal ((11384288 / 10000000 : ℚ) : ℝ)

theorem tracePairCost_eq (i j : Fin 3) :
    ENNReal.ofReal (tracedTarget (SevenDimerCertificate.dimerBlock i j) 0 : ℝ) = tracePairCost := by
  rfl

theorem tracePairCost_bound (i j : Fin 3) :
    singleCost false j * singleCost false i ≤ tracePairCost := by
  have h : ∀ i j : Fin 3, 0 ≤ checkerboardSevenInverseEndpoint (singleBlock false j) 0 ∧
      checkerboardSevenInverseEndpoint (singleBlock false j) 0 *
        checkerboardSevenInverseEndpoint (singleBlock false i) 0 ≤ 11384288 / 10000000 := by
    decide +kernel
  unfold singleCost tracePairCost
  rw [← ENNReal.ofReal_mul (by exact_mod_cast (h i j).1)]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (h i j).2)

def tracePiece (T U : Finset TV) (Z : ℝ≥0∞) : Prop :=
  ReadoutCutRatioMoment (G := Γ) (D := 7) (U \ T) 0 (fun _ ↦ none)
    (Finset.univ \ T) (Finset.univ \ U) (8 / 3) Z

theorem second_degree (hx : x ∉ T) (ha : (Γ).Adj x v)
    (hj : supportDegree Γ T v = j.val + 1) :
    supportDegree Γ (insert x T) v = j.val + 2 := by
  rw [deg_add hx, ite_eq_left ha, hj]

theorem trace_pair_order (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
    (h : 0 < i.val) :
    tracePiece T (insert v (insert x T)) tracePairCost := by
  let r : Fin 3 := ⟨i.val - 1, by omega⟩
  have hr : supportDegree Γ T x = r.val + 2 := by dsimp [r]; omega
  have hn : v ∉ insert x T := by simp [ha.ne.symm, hv]
  have h₁ := single_block ∅ (fun _ ↦ 0) Finset.univ T hx hr (dark := true) (fun _ ↦ rfl)
  have h₂ := single_block ∅ (fun _ ↦ 0) Finset.univ (insert x T) hn
    (second_degree hx ha hj) (dark := true) (fun _ ↦ rfl)
  exact (attach_block (Finset.subset_insert _ _) (Finset.subset_insert _ _) h₁ h₂).2.mono_cost
    (tracePairCost_bound r j)

theorem trace_pair (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
    (h : i = 0 → j = 0 → tracePiece T (insert x (insert v T)) tracePairCost) :
    tracePiece T (insert x (insert v T)) tracePairCost := by
  by_cases h₁ : i = 0
  · by_cases h₂ : j = 0
    · exact h h₁ h₂
    exact trace_pair_order hv hx ha.symm hj hi (by omega)
  rw [Finset.insert_comm]
  exact trace_pair_order hx hv ha hi hj (by omega)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
