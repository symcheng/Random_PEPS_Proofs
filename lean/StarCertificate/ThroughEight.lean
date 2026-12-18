import CombinedRanges
import PEPSProofs.CheckerboardEightVerified

/-! Partial coverage of ext:thm:checkerboardsixqubits. The constants work for every
eligible side length and either color. Only binary D = 7 at L ≥ 100 remains. -/

namespace PEPSProofs.ReadoutBorn

theorem checkerboard_joint_except_seven {D p : ℕ} [NeZero p] (hp : 1 < p) (hD : 6 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)],
        (D ≠ 7 ∨ p ≠ 2 ∨ n < 100) →
        ∀ (hEven : 2 ∣ n) (phase : ZMod 2),
          CheckerboardJointGuarantee n D p
            {v | checkerboardSevenBlack hEven phase v = true} C β := by
  by_cases h : 8 ≤ D ∧ p = 2
  · obtain ⟨hd, rfl⟩ := h
    obtain ⟨C, β, hC, hβ, joint⟩ := CheckerboardEight.joint hd
    exact ⟨C, β, hC, hβ, fun n _ _ _ _ ↦ joint n⟩
  obtain ⟨C, β, hC, hβ, joint⟩ := checkerboard_joint_except_three hp hD
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ hr
  exact joint n (by omega)

#print axioms checkerboard_joint_except_seven

open Lean Elab Command in
run_cmd do
  let name := ``checkerboard_joint_except_seven
  let info ← getConstInfo name
  for dep in [``checkerboard_joint_except_three, ``CheckerboardEight.joint] do
    unless info.getUsedConstantsAsSet.contains dep do
      throwError m!"{name} does not use {dep}"
  let axioms ← Lean.collectAxioms name
  let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
  unless extra.isEmpty do
    throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
