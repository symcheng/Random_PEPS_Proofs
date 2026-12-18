import SixVerified
import PEPSProofs.CheckerboardScaledTorus

/-! The eight isolated-star tables use the same tariffs after scaling.
The two guarantees share constants chosen before the torus and its color. -/

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

theorem scaled_witnesses (b : Bool) (j : Fin 4) : Nonempty (IsolatedStarWitness b j) := by
  cases b <;> fin_cases j
  · exact blackSingleWitness
  · exact blackOppositeWitness
  · exact blackAdjacentWitness
  · exact blackTripleWitness
  · exact whiteSingleWitness
  · exact whiteOppositeWitness
  · exact whiteAdjacentWitness
  · exact whiteTripleWitness

theorem checkerboard_scaled_joint {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    {D p : ℕ} [NeZero D] [NeZero p] (hD : 7 ≤ D) (hD' : D ≤ 12) (hp : 3 ≤ p)
    (hEven : 2 ∣ L) (phase : ZMod 2) :
    CheckerboardJointGuarantee L D p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 +
        (D : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  exact CheckerboardScale.joint_of_witnesses hD hD' hp hEven phase scaled_witnesses

/-- Every physical dimension at least three, with no remaining
row-count, side-length cutoff or witness premise. -/
theorem checkerboard_joint_all_higher_rows {D p : ℕ} [NeZero p] (hp : 3 ≤ p) (hD : 6 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)],
        ∀ (hEven : 2 ∣ n) (phase : ZMod 2),
          CheckerboardJointGuarantee n D p
            {v | checkerboardSevenBlack hEven phase v = true} C β := by
  have hp' : 1 < p := by omega
  by_cases h : D = 6 ∨ 13 ≤ D
  · obtain ⟨C, β, hC, hβ, joint⟩ := checkerboard_joint_verified_ranges hp' hD
    refine ⟨C, β, hC, hβ, ?_⟩
    intro n _ _ _
    exact joint n (h.elim (fun h₆ ↦ .inr (.inr h₆)) (fun h₁₃ ↦ .inl (.inl h₁₃)))
  let _ : NeZero D := ⟨by omega⟩
  have hpos : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp')
  refine ⟨(p : ℝ) / (p - 1) + (D : ℝ) ^ 4 * 2 + (D : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))),
    -Real.log (99999 / 100000) / 4, by positivity, ?_, ?_⟩
  · exact div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (by norm_num)
  intro n _ _ _ hEven phase
  exact checkerboard_scaled_joint (by omega) (by omega) hp hEven phase

#print axioms scaled_witnesses
#print axioms checkerboard_scaled_joint
#print axioms checkerboard_joint_all_higher_rows

open Lean Elab Command in
run_cmd do
  for (name, deps) in [
      (``scaled_witnesses,
        [``blackSingleWitness, ``blackOppositeWitness, ``blackAdjacentWitness, ``blackTripleWitness,
         ``whiteSingleWitness, ``whiteOppositeWitness, ``whiteAdjacentWitness, ``whiteTripleWitness]),
      (``checkerboard_scaled_joint, [``CheckerboardScale.joint_of_witnesses, ``scaled_witnesses]),
      (``checkerboard_joint_all_higher_rows,
        [``checkerboard_joint_verified_ranges, ``checkerboard_scaled_joint])] do
    let info ← getConstInfo name
    for dep in deps do
      unless info.getUsedConstantsAsSet.contains dep do
        throwError m!"{name} does not use {dep}"
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
