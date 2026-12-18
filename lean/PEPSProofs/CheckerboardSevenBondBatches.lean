import PEPSProofs.CheckerboardSevenBondScore

/-! Split all ternary codes into 27 groups of 27 batches, each containing 27 words. Check both colors. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096
local notation "W" => ReadoutEightWindow

def testCode (k : ℕ) : Bool :=
  let w : W := readoutEightWordDecode k
  if readoutEightWindowValid w && !readoutEightWindowFree w then
    costTest false w && costTest true w
  else true

theorem testCode_sound (k : ℕ) (hk : testCode k = true) (c : Bool) :
    let w : W := readoutEightWordDecode k
    readoutEightWindowValid w = true → readoutEightWindowFree w = false →
      localScore (sevenPotential false) (sevenPotential true) (exactScores sevenStrips) c w ≤
        1 / 1000000 := by
  intro w hv hf
  apply costTest_sound
  simp only [testCode, show (readoutEightWordDecode k : W) = w by rfl,
    hv, hf, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.and_eq_true] at hk
  cases c
  · exact hk.1
  · exact hk.2

def groupChecks (g : Fin 27) : Prop :=
  ∀ j : Fin 27, readoutEightShapeCheckRange testCode (729 * g.val + 27 * j.val) 27 = true

theorem check_code (hg : ∀ g, groupChecks g) (k : Fin (3 ^ 9)) : testCode k.val = true := by
  have hk : k.val < 19683 := k.isLt
  let g : Fin 27 := ⟨k.val / 729, by omega⟩
  let j : Fin 27 := ⟨k.val % 729 / 27, by omega⟩
  apply readoutEight_shapeCheckRange_sound testCode (hg g j)
  · dsimp [g,j]
    omega
  · dsimp [g,j]
    omega

theorem windows_of_groups (hg : ∀ g, groupChecks g) : SevenWindowChecks := by
  exact fun c k ↦ testCode_sound k.val (check_code hg k) c

/-- This batch contains a single valid nonfree word and exercises both colors. -/
theorem batch_example : readoutEightShapeCheckRange testCode (27 * 20) 27 = true := by
  decide +kernel

theorem joint_of_groups (hg : ∀ g, groupChecks g) {K : ℝ}
    (hs : SpinChecks) (hp : PolygonCounts) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  exact joint_of_certificate hs hp (windows_of_groups hg) hc

/-- Exact value at a maximizing word from the independent rational scan.
Rows in the Lean encoding run from bottom to top. -/
theorem tight_word :
    windowQ false ![1,0,1,1,1,0,0,1,1] = 21468309243911 / 120000000000000000000 := by
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardSeven
