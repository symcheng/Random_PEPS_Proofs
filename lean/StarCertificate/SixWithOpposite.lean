import PEPSProofs.CheckerboardSixSampling
import WhiteOpposite

/-! Use the separately checked depth-seven table in the sampling theorem. -/

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Of the eight pairs (center color, shape), the black center with
opposite white receivers is supplied by the checked table. -/
theorem checkerboard_six_joint_of_remaining_stars {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (hRest : ∀ (b : Bool) (j : Fin 4), (b, j) ≠ (true, 1) →
      Nonempty (IsolatedStarWitness b j)) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  apply checkerboard_six_joint_of_witnesses_rows hdim hEven phase
  intro b j
  by_cases he : (b, j) = (true, 1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact whiteOppositeWitness
  · exact hRest b j he

#print axioms checkerboard_six_joint_of_remaining_stars

open Lean Elab Command in
run_cmd do
  let name := ``checkerboard_six_joint_of_remaining_stars
  let info ← getConstInfo name
  for dep in [``checkerboard_six_joint_of_witnesses_rows, ``whiteOppositeWitness] do
    unless info.getUsedConstantsAsSet.contains dep do
      throwError m!"Missing direct dependency on {dep}"
  let axioms ← Lean.collectAxioms name
  let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
  unless extra.isEmpty do
    throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
