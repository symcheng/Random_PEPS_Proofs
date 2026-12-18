import PEPSProofs.CheckerboardProfilePrices
import Lean
import ThroughSeven
import PEPSProofs.AmplitudeFinitePowersAllOrders

/-! Direct consequences of two audited main theorems in upload/main.tex.
Run in the joint certificate environment, where ThroughSeven is available.
Only the D ≥ 7 sampling and order-eight statements cover whole appendix
theorems. The other two sampling statements are deliberately kept separate. -/

open MeasureTheory Filter

namespace PEPSProofs.AppendixReuse

open ReadoutBorn

/-- The conclusion of CheckerboardPaperStatement with the dimensions fixed.
The constants are chosen before the size, color, precision and protocol. -/
def Sampling (D p : ℕ) (hp : 2 ≤ p) : Prop :=
  letI : NeZero p := ⟨by omega⟩
  ∃ H B : ℝ, ∃ d : ℕ, 0 < H ∧ 0 < B ∧
    ∀ (L : ℕ) (hL : 4 ≤ L) (he : 2 ∣ L) (phase : ZMod 2),
      letI : NeZero L := ⟨by omega⟩
      letI : Fact (1 < L) := ⟨by omega⟩
      letI : Fact (2 < L) := ⟨by omega⟩
      ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
        CheckerboardPaperAt L D p {v | checkerboardSevenBlack he phase v = true} H B d ε η

-- Guard against accidentally weakening the conclusion when factoring out D and p.
example : CheckerboardPaperStatement = (∀ D p, 6 ≤ D → ∀ hp, Sampling D p hp) := rfl

end PEPSProofs.AppendixReuse


namespace PEPSProofs.ReadoutBorn.ParameterAudit

example : [6, 7, 8, 9, 10, 11, 12].map CheckerboardProfile.rows = [70, 23, 12, 7, 5, 4, 3] := by
  decide +kernel

theorem case_6_3 : AppendixReuse.Sampling 6 3 (by decide) :=
  checkerboard_joint_paper 6 3 (by decide) (by decide)
theorem case_6_4 : AppendixReuse.Sampling 6 4 (by decide) :=
  checkerboard_joint_paper 6 4 (by decide) (by decide)
theorem case_6_5 : AppendixReuse.Sampling 6 5 (by decide) :=
  checkerboard_joint_paper 6 5 (by decide) (by decide)
theorem case_6_6 : AppendixReuse.Sampling 6 6 (by decide) :=
  checkerboard_joint_paper 6 6 (by decide) (by decide)
theorem case_6_7 : AppendixReuse.Sampling 6 7 (by decide) :=
  checkerboard_joint_paper 6 7 (by decide) (by decide)
theorem case_6_8 : AppendixReuse.Sampling 6 8 (by decide) :=
  checkerboard_joint_paper 6 8 (by decide) (by decide)
theorem case_6_9 : AppendixReuse.Sampling 6 9 (by decide) :=
  checkerboard_joint_paper 6 9 (by decide) (by decide)
theorem case_6_10 : AppendixReuse.Sampling 6 10 (by decide) :=
  checkerboard_joint_paper 6 10 (by decide) (by decide)
theorem case_6_11 : AppendixReuse.Sampling 6 11 (by decide) :=
  checkerboard_joint_paper 6 11 (by decide) (by decide)
theorem case_6_12 : AppendixReuse.Sampling 6 12 (by decide) :=
  checkerboard_joint_paper 6 12 (by decide) (by decide)
theorem case_6_13 : AppendixReuse.Sampling 6 13 (by decide) :=
  checkerboard_joint_paper 6 13 (by decide) (by decide)
theorem case_6_14 : AppendixReuse.Sampling 6 14 (by decide) :=
  checkerboard_joint_paper 6 14 (by decide) (by decide)
theorem case_6_15 : AppendixReuse.Sampling 6 15 (by decide) :=
  checkerboard_joint_paper 6 15 (by decide) (by decide)
theorem case_6_16 : AppendixReuse.Sampling 6 16 (by decide) :=
  checkerboard_joint_paper 6 16 (by decide) (by decide)
theorem case_6_17 : AppendixReuse.Sampling 6 17 (by decide) :=
  checkerboard_joint_paper 6 17 (by decide) (by decide)
theorem case_6_18 : AppendixReuse.Sampling 6 18 (by decide) :=
  checkerboard_joint_paper 6 18 (by decide) (by decide)
theorem case_6_19 : AppendixReuse.Sampling 6 19 (by decide) :=
  checkerboard_joint_paper 6 19 (by decide) (by decide)
theorem case_6_20 : AppendixReuse.Sampling 6 20 (by decide) :=
  checkerboard_joint_paper 6 20 (by decide) (by decide)
theorem case_6_21 : AppendixReuse.Sampling 6 21 (by decide) :=
  checkerboard_joint_paper 6 21 (by decide) (by decide)
theorem case_6_22 : AppendixReuse.Sampling 6 22 (by decide) :=
  checkerboard_joint_paper 6 22 (by decide) (by decide)
theorem case_6_23 : AppendixReuse.Sampling 6 23 (by decide) :=
  checkerboard_joint_paper 6 23 (by decide) (by decide)
theorem case_6_24 : AppendixReuse.Sampling 6 24 (by decide) :=
  checkerboard_joint_paper 6 24 (by decide) (by decide)
theorem case_6_25 : AppendixReuse.Sampling 6 25 (by decide) :=
  checkerboard_joint_paper 6 25 (by decide) (by decide)
theorem case_6_26 : AppendixReuse.Sampling 6 26 (by decide) :=
  checkerboard_joint_paper 6 26 (by decide) (by decide)
theorem case_6_27 : AppendixReuse.Sampling 6 27 (by decide) :=
  checkerboard_joint_paper 6 27 (by decide) (by decide)
theorem case_6_28 : AppendixReuse.Sampling 6 28 (by decide) :=
  checkerboard_joint_paper 6 28 (by decide) (by decide)
theorem case_6_29 : AppendixReuse.Sampling 6 29 (by decide) :=
  checkerboard_joint_paper 6 29 (by decide) (by decide)
theorem case_6_30 : AppendixReuse.Sampling 6 30 (by decide) :=
  checkerboard_joint_paper 6 30 (by decide) (by decide)
theorem case_6_31 : AppendixReuse.Sampling 6 31 (by decide) :=
  checkerboard_joint_paper 6 31 (by decide) (by decide)
theorem case_6_32 : AppendixReuse.Sampling 6 32 (by decide) :=
  checkerboard_joint_paper 6 32 (by decide) (by decide)
theorem case_6_33 : AppendixReuse.Sampling 6 33 (by decide) :=
  checkerboard_joint_paper 6 33 (by decide) (by decide)
theorem case_6_34 : AppendixReuse.Sampling 6 34 (by decide) :=
  checkerboard_joint_paper 6 34 (by decide) (by decide)
theorem case_6_35 : AppendixReuse.Sampling 6 35 (by decide) :=
  checkerboard_joint_paper 6 35 (by decide) (by decide)
theorem case_6_36 : AppendixReuse.Sampling 6 36 (by decide) :=
  checkerboard_joint_paper 6 36 (by decide) (by decide)
theorem case_6_37 : AppendixReuse.Sampling 6 37 (by decide) :=
  checkerboard_joint_paper 6 37 (by decide) (by decide)
theorem case_6_38 : AppendixReuse.Sampling 6 38 (by decide) :=
  checkerboard_joint_paper 6 38 (by decide) (by decide)
theorem case_6_39 : AppendixReuse.Sampling 6 39 (by decide) :=
  checkerboard_joint_paper 6 39 (by decide) (by decide)
theorem case_6_40 : AppendixReuse.Sampling 6 40 (by decide) :=
  checkerboard_joint_paper 6 40 (by decide) (by decide)
theorem case_6_41 : AppendixReuse.Sampling 6 41 (by decide) :=
  checkerboard_joint_paper 6 41 (by decide) (by decide)
theorem case_6_42 : AppendixReuse.Sampling 6 42 (by decide) :=
  checkerboard_joint_paper 6 42 (by decide) (by decide)
theorem case_6_43 : AppendixReuse.Sampling 6 43 (by decide) :=
  checkerboard_joint_paper 6 43 (by decide) (by decide)
theorem case_6_44 : AppendixReuse.Sampling 6 44 (by decide) :=
  checkerboard_joint_paper 6 44 (by decide) (by decide)
theorem case_6_45 : AppendixReuse.Sampling 6 45 (by decide) :=
  checkerboard_joint_paper 6 45 (by decide) (by decide)
theorem case_6_46 : AppendixReuse.Sampling 6 46 (by decide) :=
  checkerboard_joint_paper 6 46 (by decide) (by decide)
theorem case_6_47 : AppendixReuse.Sampling 6 47 (by decide) :=
  checkerboard_joint_paper 6 47 (by decide) (by decide)
theorem case_6_48 : AppendixReuse.Sampling 6 48 (by decide) :=
  checkerboard_joint_paper 6 48 (by decide) (by decide)
theorem case_6_49 : AppendixReuse.Sampling 6 49 (by decide) :=
  checkerboard_joint_paper 6 49 (by decide) (by decide)
theorem case_6_50 : AppendixReuse.Sampling 6 50 (by decide) :=
  checkerboard_joint_paper 6 50 (by decide) (by decide)
theorem case_6_51 : AppendixReuse.Sampling 6 51 (by decide) :=
  checkerboard_joint_paper 6 51 (by decide) (by decide)
theorem case_6_52 : AppendixReuse.Sampling 6 52 (by decide) :=
  checkerboard_joint_paper 6 52 (by decide) (by decide)
theorem case_6_53 : AppendixReuse.Sampling 6 53 (by decide) :=
  checkerboard_joint_paper 6 53 (by decide) (by decide)
theorem case_6_54 : AppendixReuse.Sampling 6 54 (by decide) :=
  checkerboard_joint_paper 6 54 (by decide) (by decide)
theorem case_6_55 : AppendixReuse.Sampling 6 55 (by decide) :=
  checkerboard_joint_paper 6 55 (by decide) (by decide)
theorem case_6_56 : AppendixReuse.Sampling 6 56 (by decide) :=
  checkerboard_joint_paper 6 56 (by decide) (by decide)
theorem case_6_57 : AppendixReuse.Sampling 6 57 (by decide) :=
  checkerboard_joint_paper 6 57 (by decide) (by decide)
theorem case_6_58 : AppendixReuse.Sampling 6 58 (by decide) :=
  checkerboard_joint_paper 6 58 (by decide) (by decide)
theorem case_6_59 : AppendixReuse.Sampling 6 59 (by decide) :=
  checkerboard_joint_paper 6 59 (by decide) (by decide)
theorem case_6_60 : AppendixReuse.Sampling 6 60 (by decide) :=
  checkerboard_joint_paper 6 60 (by decide) (by decide)
theorem case_6_61 : AppendixReuse.Sampling 6 61 (by decide) :=
  checkerboard_joint_paper 6 61 (by decide) (by decide)
theorem case_6_62 : AppendixReuse.Sampling 6 62 (by decide) :=
  checkerboard_joint_paper 6 62 (by decide) (by decide)
theorem case_6_63 : AppendixReuse.Sampling 6 63 (by decide) :=
  checkerboard_joint_paper 6 63 (by decide) (by decide)
theorem case_6_64 : AppendixReuse.Sampling 6 64 (by decide) :=
  checkerboard_joint_paper 6 64 (by decide) (by decide)
theorem case_6_65 : AppendixReuse.Sampling 6 65 (by decide) :=
  checkerboard_joint_paper 6 65 (by decide) (by decide)
theorem case_6_66 : AppendixReuse.Sampling 6 66 (by decide) :=
  checkerboard_joint_paper 6 66 (by decide) (by decide)
theorem case_6_67 : AppendixReuse.Sampling 6 67 (by decide) :=
  checkerboard_joint_paper 6 67 (by decide) (by decide)
theorem case_6_68 : AppendixReuse.Sampling 6 68 (by decide) :=
  checkerboard_joint_paper 6 68 (by decide) (by decide)
theorem case_6_69 : AppendixReuse.Sampling 6 69 (by decide) :=
  checkerboard_joint_paper 6 69 (by decide) (by decide)
theorem case_7_3 : AppendixReuse.Sampling 7 3 (by decide) :=
  checkerboard_joint_paper 7 3 (by decide) (by decide)
theorem case_7_4 : AppendixReuse.Sampling 7 4 (by decide) :=
  checkerboard_joint_paper 7 4 (by decide) (by decide)
theorem case_7_5 : AppendixReuse.Sampling 7 5 (by decide) :=
  checkerboard_joint_paper 7 5 (by decide) (by decide)
theorem case_7_6 : AppendixReuse.Sampling 7 6 (by decide) :=
  checkerboard_joint_paper 7 6 (by decide) (by decide)
theorem case_7_7 : AppendixReuse.Sampling 7 7 (by decide) :=
  checkerboard_joint_paper 7 7 (by decide) (by decide)
theorem case_7_8 : AppendixReuse.Sampling 7 8 (by decide) :=
  checkerboard_joint_paper 7 8 (by decide) (by decide)
theorem case_7_9 : AppendixReuse.Sampling 7 9 (by decide) :=
  checkerboard_joint_paper 7 9 (by decide) (by decide)
theorem case_7_10 : AppendixReuse.Sampling 7 10 (by decide) :=
  checkerboard_joint_paper 7 10 (by decide) (by decide)
theorem case_7_11 : AppendixReuse.Sampling 7 11 (by decide) :=
  checkerboard_joint_paper 7 11 (by decide) (by decide)
theorem case_7_12 : AppendixReuse.Sampling 7 12 (by decide) :=
  checkerboard_joint_paper 7 12 (by decide) (by decide)
theorem case_7_13 : AppendixReuse.Sampling 7 13 (by decide) :=
  checkerboard_joint_paper 7 13 (by decide) (by decide)
theorem case_7_14 : AppendixReuse.Sampling 7 14 (by decide) :=
  checkerboard_joint_paper 7 14 (by decide) (by decide)
theorem case_7_15 : AppendixReuse.Sampling 7 15 (by decide) :=
  checkerboard_joint_paper 7 15 (by decide) (by decide)
theorem case_7_16 : AppendixReuse.Sampling 7 16 (by decide) :=
  checkerboard_joint_paper 7 16 (by decide) (by decide)
theorem case_7_17 : AppendixReuse.Sampling 7 17 (by decide) :=
  checkerboard_joint_paper 7 17 (by decide) (by decide)
theorem case_7_18 : AppendixReuse.Sampling 7 18 (by decide) :=
  checkerboard_joint_paper 7 18 (by decide) (by decide)
theorem case_7_19 : AppendixReuse.Sampling 7 19 (by decide) :=
  checkerboard_joint_paper 7 19 (by decide) (by decide)
theorem case_7_20 : AppendixReuse.Sampling 7 20 (by decide) :=
  checkerboard_joint_paper 7 20 (by decide) (by decide)
theorem case_7_21 : AppendixReuse.Sampling 7 21 (by decide) :=
  checkerboard_joint_paper 7 21 (by decide) (by decide)
theorem case_7_22 : AppendixReuse.Sampling 7 22 (by decide) :=
  checkerboard_joint_paper 7 22 (by decide) (by decide)
theorem case_8_3 : AppendixReuse.Sampling 8 3 (by decide) :=
  checkerboard_joint_paper 8 3 (by decide) (by decide)
theorem case_8_4 : AppendixReuse.Sampling 8 4 (by decide) :=
  checkerboard_joint_paper 8 4 (by decide) (by decide)
theorem case_8_5 : AppendixReuse.Sampling 8 5 (by decide) :=
  checkerboard_joint_paper 8 5 (by decide) (by decide)
theorem case_8_6 : AppendixReuse.Sampling 8 6 (by decide) :=
  checkerboard_joint_paper 8 6 (by decide) (by decide)
theorem case_8_7 : AppendixReuse.Sampling 8 7 (by decide) :=
  checkerboard_joint_paper 8 7 (by decide) (by decide)
theorem case_8_8 : AppendixReuse.Sampling 8 8 (by decide) :=
  checkerboard_joint_paper 8 8 (by decide) (by decide)
theorem case_8_9 : AppendixReuse.Sampling 8 9 (by decide) :=
  checkerboard_joint_paper 8 9 (by decide) (by decide)
theorem case_8_10 : AppendixReuse.Sampling 8 10 (by decide) :=
  checkerboard_joint_paper 8 10 (by decide) (by decide)
theorem case_8_11 : AppendixReuse.Sampling 8 11 (by decide) :=
  checkerboard_joint_paper 8 11 (by decide) (by decide)
theorem case_9_3 : AppendixReuse.Sampling 9 3 (by decide) :=
  checkerboard_joint_paper 9 3 (by decide) (by decide)
theorem case_9_4 : AppendixReuse.Sampling 9 4 (by decide) :=
  checkerboard_joint_paper 9 4 (by decide) (by decide)
theorem case_9_5 : AppendixReuse.Sampling 9 5 (by decide) :=
  checkerboard_joint_paper 9 5 (by decide) (by decide)
theorem case_9_6 : AppendixReuse.Sampling 9 6 (by decide) :=
  checkerboard_joint_paper 9 6 (by decide) (by decide)
theorem case_10_3 : AppendixReuse.Sampling 10 3 (by decide) :=
  checkerboard_joint_paper 10 3 (by decide) (by decide)
theorem case_10_4 : AppendixReuse.Sampling 10 4 (by decide) :=
  checkerboard_joint_paper 10 4 (by decide) (by decide)
theorem case_11_3 : AppendixReuse.Sampling 11 3 (by decide) :=
  checkerboard_joint_paper 11 3 (by decide) (by decide)
theorem case_7_2 : AppendixReuse.Sampling 7 2 (by decide) :=
  checkerboard_joint_paper 7 2 (by decide) (by decide)
theorem case_8_2 : AppendixReuse.Sampling 8 2 (by decide) :=
  checkerboard_joint_paper 8 2 (by decide) (by decide)

open Lean Elab Command in
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let instanceNames := [
      ``case_6_3,
      ``case_6_4,
      ``case_6_5,
      ``case_6_6,
      ``case_6_7,
      ``case_6_8,
      ``case_6_9,
      ``case_6_10,
      ``case_6_11,
      ``case_6_12,
      ``case_6_13,
      ``case_6_14,
      ``case_6_15,
      ``case_6_16,
      ``case_6_17,
      ``case_6_18,
      ``case_6_19,
      ``case_6_20,
      ``case_6_21,
      ``case_6_22,
      ``case_6_23,
      ``case_6_24,
      ``case_6_25,
      ``case_6_26,
      ``case_6_27,
      ``case_6_28,
      ``case_6_29,
      ``case_6_30,
      ``case_6_31,
      ``case_6_32,
      ``case_6_33,
      ``case_6_34,
      ``case_6_35,
      ``case_6_36,
      ``case_6_37,
      ``case_6_38,
      ``case_6_39,
      ``case_6_40,
      ``case_6_41,
      ``case_6_42,
      ``case_6_43,
      ``case_6_44,
      ``case_6_45,
      ``case_6_46,
      ``case_6_47,
      ``case_6_48,
      ``case_6_49,
      ``case_6_50,
      ``case_6_51,
      ``case_6_52,
      ``case_6_53,
      ``case_6_54,
      ``case_6_55,
      ``case_6_56,
      ``case_6_57,
      ``case_6_58,
      ``case_6_59,
      ``case_6_60,
      ``case_6_61,
      ``case_6_62,
      ``case_6_63,
      ``case_6_64,
      ``case_6_65,
      ``case_6_66,
      ``case_6_67,
      ``case_6_68,
      ``case_6_69,
      ``case_7_3,
      ``case_7_4,
      ``case_7_5,
      ``case_7_6,
      ``case_7_7,
      ``case_7_8,
      ``case_7_9,
      ``case_7_10,
      ``case_7_11,
      ``case_7_12,
      ``case_7_13,
      ``case_7_14,
      ``case_7_15,
      ``case_7_16,
      ``case_7_17,
      ``case_7_18,
      ``case_7_19,
      ``case_7_20,
      ``case_7_21,
      ``case_7_22,
      ``case_8_3,
      ``case_8_4,
      ``case_8_5,
      ``case_8_6,
      ``case_8_7,
      ``case_8_8,
      ``case_8_9,
      ``case_8_10,
      ``case_8_11,
      ``case_9_3,
      ``case_9_4,
      ``case_9_5,
      ``case_9_6,
      ``case_10_3,
      ``case_10_4,
      ``case_11_3,
      ``case_7_2,
      ``case_8_2]
  unless instanceNames.length == 105 do throwError "Incomplete checkerboard case list"
  for name in instanceNames do
    let decl ← getConstInfo name
    unless decl matches .thmInfo _ do throwError m!"Expected a theorem {name}"
    unless decl.getUsedConstantsAsSet.contains ``checkerboard_joint_paper do
      throwError m!"{name} did not use the paper entry"
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun n ↦ standard.contains n) do
      throwError m!"Unexpected axioms for {name} in {axioms}"
    logInfo m!"{name} depends on axioms {axioms}"
  logInfo "Checked 105 distinct checkerboard paper instances"

end PEPSProofs.ReadoutBorn.ParameterAudit
