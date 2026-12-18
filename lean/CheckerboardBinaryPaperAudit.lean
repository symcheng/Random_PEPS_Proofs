import PEPSProofs.CheckerboardNineJoint
import PEPSProofs.CheckerboardJointComplexity
import Lean

/-! Audit the binary D ≥ 9 branch of ext:thm:checkerboardsixqubits in the
manuscript's cost model, independently of the other parameter ranges. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem joint_paper {D : ℕ} (hD : 9 ≤ D) :
    ∃ H B : ℝ, ∃ d : ℕ, 0 < H ∧ 0 < B ∧
      ∀ (L : ℕ) (hL : 4 ≤ L) (he : 2 ∣ L) (phase : ZMod 2),
        letI : NeZero L := ⟨by omega⟩
        letI : Fact (1 < L) := ⟨by omega⟩
        letI : Fact (2 < L) := ⟨by omega⟩
        ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
          CheckerboardPaperAt L D 2 {v | checkerboardSevenBlack he phase v = true} H B d ε η := by
  obtain ⟨C, β, hC, hβ, hjoint⟩ := joint hD
  refine ⟨checkerboardLogFactor C β, checkerboardRunConstant D 2 C β, checkerboardDegree D β,
    checkerboard_logFactor_pos C hβ, checkerboard_runConstant_pos D (p := 2) (by decide) C β, ?_⟩
  intro L hL he phase
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have : Fact (2 < L) := ⟨by omega⟩
  intro ε η hε hε₁ hη hη₁
  exact checkerboard_paper_at (by omega) hL hC hβ hε hε₁ hη hη₁ (hjoint L he phase)

#print axioms joint_paper

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``joint_paper).filter
    (fun n ↦ !#[``propext, ``Classical.choice, ``Quot.sound].contains n)
  unless extra.isEmpty do
    throwError m!"joint_paper uses nonstandard axioms {extra}"
  let info ← getConstInfo ``joint_paper
  let deps := [``joint, ``checkerboard_paper_at, ``CheckerboardPaperAt,
    ``checkerboardLogFactor, ``checkerboardRunConstant, ``checkerboardDegree]
  for dep in deps do
    unless info.getUsedConstantsAsSet.contains dep do
      throwError m!"joint_paper does not use {dep}"
  logInfo m!"Checked joint_paper axioms and {deps.length} direct dependencies"

end PEPSProofs.ReadoutBorn.CheckerboardNine
