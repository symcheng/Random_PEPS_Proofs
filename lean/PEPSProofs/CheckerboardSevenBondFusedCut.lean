import PEPSProofs.CheckerboardSevenBondFusedPrice

/-! Use full physical dimension at both ends when the black outcome is not specified. -/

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
open ReadoutGraphDimer
open CheckerboardNine (mark)
variable {H B : Finset (TorusVertex L L)}

theorem trace_covers_single (i j : Fin 3) :
    singleCost false i ≤ ENNReal.ofReal (joinedTrace i j : ℝ) ∧
    singleCost false j ≤ ENNReal.ofReal (joinedTrace i j : ℝ) := by
  have h : ∀ i j, checkerboardSevenInverseEndpoint (singleBlock false i) 0 ≤ joinedTrace i j ∧
      checkerboardSevenInverseEndpoint (singleBlock false j) 0 ≤ joinedTrace i j := by
    decide +kernel
  exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast (h i j).1),
    ENNReal.ofReal_le_ofReal (by exact_mod_cast (h i j).2)⟩

theorem both_traced (y : H → Fin 2)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
    (ht : x ∈ B → x ∉ H) :
    ballPiece H y B T (insert x (insert v T)) (ENNReal.ofReal (joinedTrace i j : ℝ)) := by
  by_cases h₁ : x ∈ B
  · by_cases h₂ : v ∈ B
    · apply active_pair_bound y hx hv ha hi hj h₁ h₂
      simpa [mark, ht h₁, hw] using traced_dimensions i j
    exact outside_pair y hv hx ha.symm hi h₂ (fun h ↦ (ht h₁ h).elim) (trace_covers_single i j).1
  rw [Finset.insert_comm]
  exact outside_pair y hx hv ha hj h₁ (fun h ↦ (hw h).elim) (trace_covers_single i j).2

theorem trace_joined (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1) :
    tracePiece T (insert x (insert v T)) (ENNReal.ofReal (joinedTrace i j : ℝ)) := by
  apply trace_of_empty
  exact both_traced _ hx hv ha (Finset.notMem_empty _) hi hj (fun _ ↦ Finset.notMem_empty _)

theorem joined_block (y : H → Fin 2) (B : Finset TV)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1) :
    afterSeed Γ H y B T (insert x (insert v T)) (ballPairCost i j)
      (ENNReal.ofReal (joinedTrace i j : ℝ)) := by
  exact ⟨mixed_dimer y B hx hv ha hw hi hj, trace_joined hx hv ha hi hj⟩

theorem afterSeed_weaken {U : Finset TV} {y : H → Fin 2} {a z A Z : ℝ≥0∞}
    (h : afterSeed Γ H y B T U a z) (ha : a ≤ A) (hz : z ≤ Z) :
    afterSeed Γ H y B T U A Z := by
  exact ⟨h.1.mono_cost ha, h.2.mono_cost hz⟩

theorem donor_degree (hx : x ∉ T) (ha : (Γ).Adj x v)
    (hj : supportDegree Γ (insert x T) v = j.val + 2) :
    supportDegree Γ T v = j.val + 1 := by
  rw [deg_add hx, ite_eq_left ha] at hj
  omega

end PEPSProofs.ReadoutBorn.CheckerboardSeven
