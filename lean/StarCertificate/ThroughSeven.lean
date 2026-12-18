import ThroughEight
import PEPSProofs.CheckerboardSevenRouteJoint
import PEPSProofs.CheckerboardSevenSpinGenerated.Checked
import PEPSProofs.CheckerboardSevenPolygonCertificate
import PEPSProofs.CheckerboardJointComplexity
/-! Assemble the fixed-order and adaptive claims of ext:thm:checkerboardsixqubits.
Both the spin comparisons and the directional polygon series are proved inputs. -/

namespace PEPSProofs.ReadoutBorn

open CheckerboardSeven

theorem checkerboard_joint_seven :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  obtain ⟨H, hH, hf⟩ := seven_strip_checks
  exact joint_of_windows certifiedSpinChecks polygonSeries_seven hH
    (seven_window_budget seven_windows) hf SevenBoundary.routed_cuts

theorem checkerboard_joint_all_parameters {D p : ℕ} [NeZero p] (hp : 1 < p) (hD : 6 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)],
        ∀ (hEven : 2 ∣ n) (phase : ZMod 2),
          CheckerboardJointGuarantee n D p
            {v | checkerboardSevenBlack hEven phase v = true} C β := by
  by_cases h : D = 7 ∧ p = 2
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨C,hC,joint⟩ := checkerboard_joint_seven
    exact ⟨C,1 / 2000,hC,by norm_num,joint⟩
  obtain ⟨C,β,hC,hβ,joint⟩ := checkerboard_joint_except_seven hp hD
  exact ⟨C,β,hC,hβ,fun n _ _ _ ↦ joint n (by omega)⟩

theorem checkerboard_joint_paper : CheckerboardPaperStatement := by
  exact checkerboard_paper_of_joint @checkerboard_joint_all_parameters

#print axioms checkerboard_joint_seven
#print axioms checkerboard_joint_all_parameters
#print axioms checkerboard_joint_paper

open Lean Elab Command in
run_cmd do
  let entries : List (Name × List Name) := [
    (``checkerboard_joint_seven, [``seven_strip_checks, ``joint_of_windows,
      ``certifiedSpinChecks, ``polygonSeries_seven, ``seven_window_budget, ``seven_windows,
      ``SevenBoundary.routed_cuts]),
    (``checkerboard_joint_all_parameters, [``checkerboard_joint_except_seven, ``checkerboard_joint_seven]),
    (``checkerboard_joint_paper, [``CheckerboardPaperStatement, ``checkerboard_paper_of_joint,
      ``checkerboard_joint_all_parameters])]
  for (name, deps) in entries do
    let info ← getConstInfo name
    for dep in deps do
      unless info.getUsedConstantsAsSet.contains dep do
        throwError m!"{name} does not use {dep}"
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter (fun n ↦ !#[``propext, ``Quot.sound, ``Classical.choice].contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

end PEPSProofs.ReadoutBorn
