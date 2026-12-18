import SixWithOpposite
import WhiteSingle
import WhiteAdjacent

/-! Apply all checked one- and two-arm white-receiver tables to sampling. -/

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The five remaining tables are the white triple and the four shapes
with black receivers. The Boolean index denotes the center color. -/
theorem checkerboard_six_joint_of_five_stars {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hTriple : Nonempty (IsolatedStarWitness true 3))
    (hBlack : ∀ j, Nonempty (IsolatedStarWitness false j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  apply checkerboard_six_joint_of_remaining_stars hdim hEven phase
  intro b j hn
  cases b
  · exact hBlack j
  · fin_cases j
    · exact whiteSingleWitness
    · exact (hn rfl).elim
    · exact whiteAdjacentWitness
    · exact hTriple

#print axioms checkerboard_six_joint_of_five_stars

open Lean Elab Command in
run_cmd do
  let name := ``checkerboard_six_joint_of_five_stars
  let info ← getConstInfo name
  for dep in [``checkerboard_six_joint_of_remaining_stars, ``whiteSingleWitness, ``whiteAdjacentWitness] do
    unless info.getUsedConstantsAsSet.contains dep do
      throwError m!"Missing direct dependency on {dep}"
  let axioms ← Lean.collectAxioms name
  let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
  unless extra.isEmpty do
    throwError m!"{name} uses nonstandard axioms {extra}"

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``whiteOppositeWitness "star" 1150

end PEPSProofs.ReadoutBorn
