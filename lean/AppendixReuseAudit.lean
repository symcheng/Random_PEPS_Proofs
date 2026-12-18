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

/-- ext:thm:checkerboardseven, including adaptive stopping and the cost bound. -/
theorem checkerboardSeven (D p : ℕ) (hD : 7 ≤ D) (hp : 2 ≤ p) : Sampling D p hp := by
  exact checkerboard_joint_paper D p (le_trans (by decide : 6 ≤ 7) hD) hp

open AmplitudeFinitePowers AmplitudeFinitePowers.Domain
open TNLean.PEPS (TorusVertex torusGraph)

/-- amp:thm:edgecorrect. The same c is used for the two size restrictions
and the impurity estimate, with a common threshold for both geometries. -/
theorem edgeCorrect :
    ∃ (D₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ D : ℕ, D₀ ≤ D →
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
        (∀ t : Domain L, c * Real.exp (-C * t.size / (D : ℝ) ^ 8) ≤
          ∫ x, 1 - t.P D x ∂law L D) ∧
        (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w →
          (L : ℝ) ^ 2 ≤ c * (D : ℝ) ^ 8 →
          1 < ∫ x, pairError v w x ∂law L D) ∧
        (∀ r : ℕ, 1 ≤ r → 4 * r < L → (r : ℝ) ≤ c * (D : ℝ) ^ 4 →
          1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r) := by
  obtain ⟨⟨D₀, a, C, ha, hC, hmain⟩, limits, _⟩ := finite_powers 8
  obtain ⟨D₁, hlimits⟩ := eventually_atTop.1 limits
  refine ⟨max D₀ D₁, min a 1, C, lt_min ha zero_lt_one, hC, ?_⟩
  intro D hD L _ _
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hD
  obtain ⟨torus, hprefix⟩ := hlimits D h₁ L
  have scale (k : ℕ) : min a 1 * (D : ℝ) ^ k ≤ (D : ℝ) ^ k :=
    mul_le_of_le_one_left (by positivity) (min_le_right _ _)
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left a 1) (Real.exp_pos _).le).trans
      (hmain D h₀ L t).1
  · intro v w hL hne hsep hsize
    exact torus v w hL hne hsep (by exact_mod_cast hsize.trans (scale 8))
  · intro r hr hfit hsize
    have hrD : r ≤ D ^ 4 := by exact_mod_cast hsize.trans (scale 4)
    apply hprefix r hr hfit
    calc
      r ^ 2 ≤ (D ^ 4) ^ 2 := Nat.pow_le_pow_left hrD 2
      _ = D ^ 8 := (pow_mul D 4 2).symm

/-- Sampling part only of ext:thm:checkerboardeight. There is no claim
here on prescribed outcomes or cross-ratios at projected holes. -/
theorem checkerboardEight_sampling (D p : ℕ) (hD : 8 ≤ D) (hp : 2 ≤ p) :
    Sampling D p hp := by
  exact checkerboard_joint_paper D p (le_trans (by decide : 6 ≤ 8) hD) hp

/-- Sampling part only of ext:thm:checkerboardsixthree. The additional
prescribed-outcome statement for p ≥ 4 is separate. -/
theorem checkerboardSixThree_sampling (D p : ℕ) (hD : 6 ≤ D) (hp : 3 ≤ p) :
    Sampling D p (le_trans (by decide : 2 ≤ 3) hp) := by
  exact checkerboard_joint_paper D p hD (le_trans (by decide : 2 ≤ 3) hp)

-- Check the two entire theorems and the two sampling-only consequences.
-- Only the former belong in the manuscript coverage count.
open Lean Elab Command in
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let entries := [
    (``checkerboardSeven, ``checkerboard_joint_paper),
    (``edgeCorrect, ``AmplitudeFinitePowers.finite_powers),
    (``checkerboardEight_sampling, ``checkerboard_joint_paper),
    (``checkerboardSixThree_sampling, ``checkerboard_joint_paper)]
  for (name, parent) in entries do
    let decl ← getConstInfo name
    unless decl matches .thmInfo _ do throwError m!"Expected a theorem {name}"
    unless decl.getUsedConstantsAsSet.contains parent do
      throwError m!"{name} did not use {parent}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun n ↦ standard.contains n) do
      throwError m!"Unexpected axioms for {name} in {axioms}"
    logInfo m!"{name} uses {parent} directly and depends on axioms {axioms}"
  logInfo "Checked appendix reuse: two full theorems and two sampling clauses"

end PEPSProofs.AppendixReuse
