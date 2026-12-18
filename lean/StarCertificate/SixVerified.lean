import SixWithBlackTriple
import BlackSingle
import WhiteTriple

/-! Both checkerboard sampling protocols at D = 6 and every p ≥ 2. -/

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The eight kernel-checked tables discharge all star premises. -/
theorem checkerboard_six_joint_verified_rows {p : ℕ} [NeZero p] (hdim : 2 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2) :
    CheckerboardJointGuarantee L 6 p {v | checkerboardSevenBlack hEven phase v = true}
      ((p : ℝ) / (p - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  exact checkerboard_six_joint_of_two_stars hdim hEven phase whiteTripleWitness blackSingleWitness

/-- Across all currently proved parameters, the positive constants can be
chosen before the even side length, the color, and either sampling protocol. -/
theorem checkerboard_joint_verified_ranges {D p : ℕ} [NeZero p] (hp : 1 < p) (hD : 6 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)],
        CheckerboardContourRange D p ∨ n < 100 ∨ D = 6 →
        ∀ (hEven : 2 ∣ n) (phase : ZMod 2),
          CheckerboardJointGuarantee n D p
            {v | checkerboardSevenBlack hEven phase v = true} C β := by
  by_cases h : D = 6
  · subst D
    have hpos : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
    refine ⟨(p : ℝ) / (p - 1) + 6 ^ 4 * 2 + 6 ^ 4 * (15 * (512 / (99999 / 100000))),
      -Real.log (99999 / 100000) / 4, by positivity, ?_, ?_⟩
    · exact div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (by norm_num)
    · intro n _ _ _ _ hEven phase
      exact checkerboard_six_joint_verified_rows hp hEven phase
  obtain ⟨C, β, hC, hβ, joint⟩ := checkerboard_joint_sampling hp hD
  refine ⟨C, β, hC, hβ, ?_⟩
  intro n _ _ _ hr
  exact joint n (hr.imp_right fun s ↦ s.resolve_right h)

theorem checkerboard_six_joint_verified (hEven : 2 ∣ L) (phase : ZMod 2) :
    CheckerboardJointGuarantee L 6 2 {v | checkerboardSevenBlack hEven phase v = true}
      ((2 : ℝ) / (2 - 1) + (6 : ℝ) ^ 4 * 2 +
        (6 : ℝ) ^ 4 * (15 * (512 / (99999 / 100000))))
      ((-Real.log (99999 / 100000)) / 4) := by
  simpa only [Nat.cast_ofNat] using
    checkerboard_six_joint_verified_rows (by decide : 2 ≤ 2) hEven phase

#print axioms checkerboard_six_joint_verified
#print axioms checkerboard_six_joint_verified_rows
#print axioms checkerboard_joint_verified_ranges

open Lean Elab Command in
run_cmd do
  for (name, deps) in [
      (``checkerboard_six_joint_verified, [``checkerboard_six_joint_verified_rows]),
      (``checkerboard_six_joint_verified_rows,
        [``checkerboard_six_joint_of_two_stars, ``whiteTripleWitness, ``blackSingleWitness]),
      (``checkerboard_joint_verified_ranges,
        [``checkerboard_six_joint_verified_rows, ``checkerboard_joint_sampling])] do
    let info ← getConstInfo name
    for dep in deps do
      unless info.getUsedConstantsAsSet.contains dep do
        throwError m!"{name} does not use {dep}"
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
