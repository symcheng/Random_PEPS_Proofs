import PEPSProofs.CheckerboardSevenBondTracePrice

/-! Merge a white singleton with a black singleton at the receiving end of a segment. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}
open SevenDimerCertificate

def blackPrice (i : Fin 3) (k : ℕ) :=
  ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl i) k : ℝ)

def tracePrice (i : Fin 3) (k : ℕ) :=
  ENNReal.ofReal (tracedTarget (.inl i) k : ℝ)

def nextSlot (i : Fin 3) (hi : i.val ≤ 1) : Fin 3 := ⟨i.val + 1, by omega⟩

def joinedCost (i j : Fin 3) : ℚ :=
  checkerboardSevenInverseEndpoint (dimerBlock i j) 0

/-- Both endpoints are traced. The two asymmetric cases are allowed to swap
the Gaussian factors before applying their cubic bounds. -/
def joinedTrace (i j : Fin 3) : ℚ :=
  match i.val, j.val with
  | 0, 0 => 11384288 / 10000000
  | 0, 1 | 1, 0 => 1063 / 1000
  | 0, 2 | 2, 0 => 1054 / 1000
  | 1, 1 => 1015 / 1000
  | 1, 2 | 2, 1 => 1009 / 1000
  | _, _ => joinedCost i j

theorem joined_budget :
    ∀ (i j k : Fin 3) (hi : i.val ≤ 1), k.val + i.val ≤ 2 →
      let w := checkerboardSevenInverseEndpoint (singleBlock false j) 0
      0 ≤ w ∧ joinedCost (nextSlot i hi) j ≤ w * checkerboardSevenInverseEndpoint (.inl i) k ∧
        joinedTrace (nextSlot i hi) j ≤ w * tracedTarget (.inl i) k := by
  decide +kernel

theorem joined_prices (i j : Fin 3) (hi : i.val ≤ 1) {k : ℕ} (hk : k + i.val ≤ 2) :
    ballPairCost (nextSlot i hi) j ≤ singleCost false j * blackPrice i k ∧
    ENNReal.ofReal (joinedTrace (nextSlot i hi) j : ℝ) ≤ singleCost false j * tracePrice i k := by
  obtain ⟨hw, ha, hz⟩ := joined_budget i j ⟨k, by omega⟩ hi hk
  have h : 0 ≤ (checkerboardSevenInverseEndpoint (singleBlock false j) 0 : ℝ) := by
    exact_mod_cast hw
  unfold ballPairCost singleCost blackPrice tracePrice
  rw [← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul h]
  unfold joinedCost at ha
  exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast ha),
    ENNReal.ofReal_le_ofReal (by exact_mod_cast hz)⟩

def cubeBound (a c : ℕ) (q : ℚ) : Prop :=
  radialMajorantQ (a * 7) * radialMajorantQ (c * 7) * angularUpper a c ^ 3 ≤ q ^ 3

theorem dimension_of_cube {a c : ℕ} {q : ℚ} (ha : 7 ≤ a) (hc : 7 ≤ c) (hq : 0 ≤ q)
    (ht : cubeBound a c q) :
    readoutDimerDimensionMoment a c 7 (8 / 3) ≤ ENNReal.ofReal (q : ℝ) := by
  rw [readoutDimerDimensionMoment_eq_frobenius (by omega) (by omega) (by decide) (by norm_num)]
  exact gaussianDimer_of_cubes ha hc hq ht

theorem cube_98_14 : cubeBound 98 14 (1063 / 1000) := by
  unfold cubeBound
  decide +kernel

theorem cube_686_14 : cubeBound 686 14 (1054 / 1000) := by
  unfold cubeBound
  decide +kernel

theorem cube_98_98 : cubeBound 98 98 (1015 / 1000) := by
  unfold cubeBound
  decide +kernel

theorem cube_686_98 : cubeBound 686 98 (1009 / 1000) := by
  unfold cubeBound
  decide +kernel

theorem traced_dimensions (i j : Fin 3) :
    readoutDimerDimensionMoment (2 * 7 ^ (i.val + 1)) (2 * 7 ^ (j.val + 1)) 7 (8 / 3) ≤
      ENNReal.ofReal (joinedTrace i j : ℝ) := by
  have h₁ := dimension_of_cube (by decide) (by decide) (by norm_num) cube_98_14
  have h₂ := dimension_of_cube (by decide) (by decide) (by norm_num) cube_686_14
  have h₃ := dimension_of_cube (by decide) (by decide) (by norm_num) cube_98_98
  have h₄ := dimension_of_cube (by decide) (by decide) (by norm_num) cube_686_98
  fin_cases i <;> fin_cases j
  · exact small_trace
  · rw [readoutDimerDimensionMoment_swap]; exact h₁
  · rw [readoutDimerDimensionMoment_swap]; exact h₂
  · exact h₁
  · exact h₃
  · rw [readoutDimerDimensionMoment_swap]; exact h₄
  · exact h₂
  · exact h₄
  exact (readoutDimerDimensionMoment_mono (by decide) (by decide) (by decide)
    (by decide) le_rfl le_rfl (by norm_num)).trans (native_pair_price 2 2)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
