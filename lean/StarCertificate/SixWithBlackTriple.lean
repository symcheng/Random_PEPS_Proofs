import SixWithBlackPairs
import BlackTriple

/-! Supply the black triple at a white center for either sampling protocol. -/

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The two remaining shapes have different center colors. -/
theorem checkerboard_six_joint_of_two_stars {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hWhiteTriple : Nonempty (IsolatedStarWitness true 3))
    (hBlackSingle : Nonempty (IsolatedStarWitness false 0)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  exact checkerboard_six_joint_of_three_stars hdim hEven phase hWhiteTriple hBlackSingle blackTripleWitness

#print axioms checkerboard_six_joint_of_two_stars

open Lean Elab Command in
run_cmd do
  let name := ``checkerboard_six_joint_of_two_stars
  let info ← getConstInfo name
  for dep in [``checkerboard_six_joint_of_three_stars, ``blackTripleWitness] do
    unless info.getUsedConstantsAsSet.contains dep do
      throwError m!"Missing direct dependency on {dep}"
  let axioms ← Lean.collectAxioms name
  let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
  unless extra.isEmpty do
    throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
