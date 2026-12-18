import ScaledVerified
import PEPSProofs.CheckerboardDirectSampling

/-! Partial coverage of ext:thm:checkerboardsixqubits. For D = 7, 8, 9
and p = 2 the exact fallback still applies below side length 100. -/

namespace PEPSProofs.ReadoutBorn

theorem checkerboard_joint_except_three {D p : ℕ} [NeZero p] (hp : 1 < p) (hD : 6 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)],
        (3 ≤ p ∨ D = 6 ∨ 10 ≤ D ∨ n < 100) →
        ∀ (hEven : 2 ∣ n) (phase : ZMod 2),
          CheckerboardJointGuarantee n D p
            {v | checkerboardSevenBlack hEven phase v = true} C β := by
  by_cases h : 3 ≤ p
  · obtain ⟨C, β, hC, hβ, joint⟩ := checkerboard_joint_all_higher_rows h hD
    exact ⟨C, β, hC, hβ, fun n _ _ _ _ ↦ joint n⟩
  have he : p = 2 := by omega
  subst p
  by_cases hd : 10 ≤ D
  · obtain ⟨C, β, hC, hβ, joint⟩ := CheckerboardDirect.joint hd
    exact ⟨C, β, hC, hβ, fun n _ _ _ _ ↦ joint n⟩
  obtain ⟨C, β, hC, hβ, joint⟩ := checkerboard_joint_verified_ranges hp hD
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ hr
  exact joint n (.inr (by omega))

#print axioms checkerboard_joint_except_three

open Lean Elab Command in
run_cmd do
  let name := ``checkerboard_joint_except_three
  let info ← getConstInfo name
  for dep in [``checkerboard_joint_all_higher_rows, ``CheckerboardDirect.joint,
      ``checkerboard_joint_verified_ranges] do
    unless info.getUsedConstantsAsSet.contains dep do
      throwError m!"{name} does not use {dep}"
  let axioms ← Lean.collectAxioms name
  let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
  unless extra.isEmpty do
    throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
