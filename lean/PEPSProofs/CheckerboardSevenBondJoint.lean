import PEPSProofs.CheckerboardSevenBondTorusPrice
import PEPSProofs.ReadoutDeletionWideStep

/-! The remaining hypotheses for binary sampling: integer spin checks,
two conditional inverse moments on actual cuts, and their weighted tail. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem white_history (he : 2 ∣ L) (phase : ZMod 2) (P : Finset TV) (y : P → Fin 2)
    (hp : (↑P : Set TV) ⊆ {v | checkerboardSevenBlack he phase v = true}) :
    ∀ x, whiteSite he phase x = true → history P y x = none := by
  intro x hx
  have hn : x ∉ P := by
    intro h
    have hb : checkerboardSevenBlack he phase x = true := hp h
    simp [whiteSite, hb] at hx
  rw [history, dite_eq_right hn]

def MomentTail (he : 2 ∣ L) (phase : ZMod 2) (h : TV → Option (Fin 2))
    (B : Finset TV) (v : TV) (R : ℝ) : Prop :=
  ∃ A Z : Finset TV → ℝ≥0∞,
    (∀ S ∈ exteriorRootComponents Γ B v,
      ReadoutCutRatioMoment (G := Γ) (D := 7) (checkerboardSevenFaceHalo S)
        0 h B (B ∩ exterior S) (8 / 3) (A S) ∧
      ReadoutCutRatioMoment (G := Γ) (D := 7) (checkerboardSevenFaceHalo S)
        0 (fun _ ↦ none) Finset.univ (exterior S) (8 / 3) (Z S)) ∧
    (∑ S ∈ exteriorRootComponents Γ B v,
      holderBound (ENNReal.ofReal (torusPrice S v (whiteSite he phase))) (A S) (Z S)) ≤
        ENNReal.ofReal (2 * R)

theorem costBound_of_momentTail (H : SpinChecks) (he : 2 ∣ L) (phase : ZMod 2)
    (h : TV → Option (Fin 2)) (hw : ∀ x, whiteSite he phase x = true → h x = none)
    (B : Finset TV) (v : TV) {R : ℝ} (hm : MomentTail he phase h B v R) :
    costBound 7 h B v R := by
  obtain ⟨A, Z, hz, ht⟩ := hm
  refine ⟨fun S ↦ holderBound (ENNReal.ofReal (torusPrice S v (whiteSite he phase))) (A S) (Z S), ?_, ht⟩
  intro S hs
  obtain ⟨ha, hb⟩ := hz S hs
  exact supportCost_of_spinChecks H he phase h hw B S v ((mem_exteriorRootComponents Γ B v S).mp hs).1
    (connected_of_mem_exteriorRootComponents Γ hs) ha hb le_rfl

/-- Conditional fixed-order and stopped adaptive conclusion for either measured color.
The constants must be shared across all tori, phases, histories and next sites. -/
theorem joint_of_spin_and_tail (H : SpinChecks) {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (tail : ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)]
      (he : 2 ∣ n) (phase : ZMod 2) (r : ℕ), checkerboardUseBall n r →
      ∀ (P : Finset (TorusVertex n n)) (y : P → Fin 2) (v : TorusVertex n n),
        (↑P : Set _) ⊆ {x | checkerboardSevenBlack he phase x = true} →
        checkerboardSevenBlack he phase v = true → v ∉ P →
        MomentTail he phase (history P y) (torusPrefixBall v r) v (C * Real.exp (-β) ^ r)) :
    ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
      CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true} C β := by
  intro n _ _ _ he phase
  apply joint_of_cost (by decide : 2 ≤ 7) _ hC hβ
  intro r hr P y v hp hv hn
  exact costBound_of_momentTail H he phase _ (white_history he phase P y hp) _ _
    (tail n he phase r hr P y v hp hv hn)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
