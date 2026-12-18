import PEPSProofs.ReadoutLargeBond
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Count the elementary square contours at the large-bond radius. A
canonical polygon word starts at the leftmost lowest vertex, starts east
and returns south. Subsequent steps have at most three nonreversing choices. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

def turn (direction : Fin 4) (relative : Fin 3) : Fin 4 :=
  direction + ⟨relative.val, by omega⟩ - 1

def step (direction : Fin 4) : ℤ × ℤ :=
  if direction = 0 then (1, 0) else if direction = 1 then (0, 1)
  else if direction = 2 then (-1, 0) else (0, -1)

def polygonDirections {k : ℕ} (word : Fin k → Fin 3) : List (Fin 4) :=
  ((List.ofFn word).scanl turn 0) ++ [3]

def polygonVertices {k : ℕ} (word : Fin k → Fin 3) : List (ℤ × ℤ) :=
  ((polygonDirections word).scanl (fun v d ↦ (v.1 + (step d).1, v.2 + (step d).2)) (0, 0)).tail

/-- A closed, simple grid contour with the prescribed starting point and
orientation. The list of checked vertices omits the first visit to the origin. -/
def isPolygon {k : ℕ} (word : Fin k → Fin 3) : Prop :=
  let vs := polygonVertices word
  vs.getLast? = some (0, 0) ∧ vs.Nodup ∧
    ∀ v ∈ vs, 0 < v.1 ∨ v.1 = 0 ∧ 0 ≤ v.2

private instance {k : ℕ} (word : Fin k → Fin 3) : Decidable (isPolygon word) := by
  unfold isPolygon
  infer_instance

/-- The encoded count of simple square contours of even length 2n + 4.
The first and last headings are fixed and 2n + 2 relative turns are stored. -/
def elementaryPolygonCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n + 2) → Fin 3)).filter isPolygon).card

theorem elementaryPolygonCount_zero : elementaryPolygonCount 0 = 1 := by decide +kernel
theorem elementaryPolygonCount_one : elementaryPolygonCount 1 = 2 := by decide +kernel

theorem elementaryPolygonCount_le (n : ℕ) : elementaryPolygonCount n ≤ 3 ^ (2 * n + 2) := by
  simpa [elementaryPolygonCount, Fintype.card_fun] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 * n + 2) → Fin 3)))) isPolygon

noncomputable section

/-- The large-bond polygon series by half-perimeter beyond four. -/
def elementaryPolygonSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)

/-- At large bonds, fixing the two end headings suffices to give the
elementary polygon estimate, using only the exact length-four and length-six counts. -/
theorem elementaryPolygonSeries_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 32) :
    0 ≤ elementaryPolygonSeries z ∧ elementaryPolygonSeries z ≤ 2 * z ^ 4 := by
  let a := fun n ↦ (elementaryPolygonCount (n + 2) : ℝ) * z ^ (2 * (n + 2) + 4)
  let b := fun n : ℕ ↦ (729 * z ^ 8) * (9 * z ^ 2) ^ n
  have hz₂ : 0 ≤ 9 * z ^ 2 := by positivity
  have hsmall : 9 * z ^ 2 < 1 := by
    have hsq := pow_le_pow_left₀ hz hz' 2
    norm_num at hsq
    linarith
  have hb : Summable b := (summable_geometric_of_lt_one hz₂ hsmall).mul_left _
  have hle : ∀ n, a n ≤ b n := by
    intro n
    calc
      _ ≤ (3 : ℝ) ^ (2 * (n + 2) + 2) * z ^ (2 * (n + 2) + 4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast elementaryPolygonCount_le (n + 2)) (pow_nonneg hz _)
      _ = _ := by
        dsimp only [b]
        rw [show 2 * (n + 2) + 2 = 2 * n + 6 by omega,
          show 2 * (n + 2) + 4 = 2 * n + 8 by omega, pow_add, pow_mul, pow_add, pow_mul, mul_pow]
        norm_num
        ring
  have hs : Summable a := Summable.of_nonneg_of_le (fun n ↦ by dsimp only [a]; positivity) hle hb
  have hs' : Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)) :=
    (summable_nat_add_iff 2).mp hs
  have hsum : elementaryPolygonSeries z = z ^ 4 + 2 * z ^ 6 + ∑' n, a n := by
    unfold elementaryPolygonSeries
    rw [← hs'.sum_add_tsum_nat_add 2]
    norm_num [Finset.sum_range_succ, elementaryPolygonCount_zero, elementaryPolygonCount_one, a]
  have htail : (∑' n, a n) ≤ (729 * z ^ 8) / (1 - 9 * z ^ 2) := by
    refine (hs.tsum_le_tsum hle hb).trans_eq ?_
    dsimp only [b]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hz₂ hsmall, div_eq_mul_inv]
  constructor
  · exact tsum_nonneg fun n ↦ by positivity
  · have hsq : z ^ 2 ≤ (5 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hz hz' 2
    have hfour : z ^ 4 ≤ (5 / 32 : ℝ) ^ 4 := pow_le_pow_left₀ hz hz' 4
    have hden : (0 : ℝ) < 1 - 9 * z ^ 2 := sub_pos.mpr hsmall
    have hratio : (729 * z ^ 4) / (1 - 9 * z ^ 2) ≤ 3 / 4 := by
      apply (div_le_iff₀ hden).mpr
      norm_num at hsq hfour
      linarith only [hsq, hfour]
    have hscaled := mul_le_mul_of_nonneg_left hratio (pow_nonneg hz 4)
    have hscaled' := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * z ^ 4)
    rw [hsum]
    calc
      _ ≤ z ^ 4 + 2 * z ^ 6 + 729 * z ^ 8 / (1 - 9 * z ^ 2) :=
        add_le_add_right htail _
      _ = z ^ 4 + 2 * z ^ 4 * z ^ 2 + z ^ 4 * (729 * z ^ 4 / (1 - 9 * z ^ 2)) := by ring
      _ ≤ 2 * z ^ 4 := by
        norm_num at hscaled'
        linarith only [hscaled, hscaled', pow_nonneg hz 4]

/-- The explicitly counted polygon series discharges the large-bond
exterior-rate comparison at its prescribed radius. -/
theorem largeBond_elementaryPolygonSeries_rate {d q : ℝ} (hd : 64 ≤ d)
    (h_decay : 48 ≤ d ^ 2 * decayParameter q) :
    supportRate d q (elementaryPolygonSeries (largeBondPolygonRadius d)) <
      Real.exp (-decayParameter q / 8) := by
  have hsqrt : 8 ≤ Real.sqrt d := by
    have h := Real.sqrt_le_sqrt hd
    norm_num at h
    exact h
  have hrad : largeBondPolygonRadius d ≤ 5 / 32 := by
    unfold largeBondPolygonRadius
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ⟨h₀, hG⟩ := elementaryPolygonSeries_le (z := largeBondPolygonRadius d)
    (by unfold largeBondPolygonRadius; positivity) hrad
  exact largeBond_supportRate_lt hd h₀ hG h_decay

end

end PEPSProofs.ReadoutBorn
