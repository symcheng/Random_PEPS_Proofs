import PEPSProofs.BiasConstantPartialSpin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Interpret the checked integer rows as inequalities on real weights. -/

noncomputable section

namespace PEPSProofs.BiasConstant.PartialSpin

abbrev Spin := Fin sites.length

def data (x : Spin) : Site := sites.get x

theorem card_spin : Fintype.card Spin = 196 := by
  rw [Fintype.card_fin, sites_length]

instance sites_ne : NeZero sites.length := ⟨by rw [sites_length]; decide⟩

theorem site_bounds (x : Spin) :
    let s := data x
    1 ≤ s.size ∧ s.size ≤ 4 ∧ 1 ≤ s.rad ∧
      s.lo ^ 2 ≤ s.rad * scale ^ 2 ∧ s.rad * scale ^ 2 ≤ s.hi ^ 2 ∧
      0 < s.hi ∧ 0 < s.q ∧ overlap s.bits s.bits = s.rad := by
  have hx := List.all_eq_true.mp checked_sites (data x) (List.get_mem _ _)
  exact of_decide_eq_true hx

theorem valid_row (x : Spin) :
    (∀ y ∈ sites, overlap (data x).bits y.bits ≤ (data x).rad) ∧
      test (data x) false = true ∧ test (data x) true = true := by
  have h := List.all_eq_true.mp checked_rows (data x) (List.get_mem _ _)
  simpa only [validRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] using h

theorem integer_row (x : Spin) (b : Bool) :
    125 * (data x).hi * (∑ y : Spin, term (data x) (data y) b) ≤
      132 * (data x).lo * (data x).q * denom * scale ^ 2 := by
  have ht : test (data x) b = true := by
    cases b
    · exact (valid_row x).2.1
    · exact (valid_row x).2.2
  have hs : (∑ y : Spin, term (data x) (data y) b) =
      (sites.map fun y ↦ term (data x) y b).sum := by
    rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
    rfl
  rw [hs]
  exact of_decide_eq_true ht

def w (x : Spin) : ℝ := Real.sqrt (data x).rad
def lo (x : Spin) : ℝ := (data x).lo / (scale : ℝ)
def hi (x : Spin) : ℝ := (data x).hi / (scale : ℝ)
def gauge (x : Spin) : ℝ := (data x).q / ((data x).hi : ℝ)
def cost (x : Spin) : ℝ := (data x).cost / (denom : ℝ)
def mult (x y : Spin) : ℝ := overlap (data x).bits (data y).bits

theorem w_ge (x : Spin) : 1 ≤ w x := by
  rw [w, Real.one_le_sqrt]
  exact_mod_cast (site_bounds x).2.2.1

theorem rounding (x : Spin) : lo x ≤ w x ∧ w x ≤ hi x := by
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  have hw : 0 ≤ w x := zero_le_one.trans (w_ge x)
  have he : (w x * (scale : ℝ)) ^ 2 = ((data x).rad : ℝ) * (scale : ℝ) ^ 2 := by
    rw [mul_pow, w, Real.sq_sqrt (by positivity)]
  rw [lo, hi, div_le_iff₀ hs, le_div_iff₀ hs,
    ← sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hw hs.le),
    ← sq_le_sq₀ (mul_nonneg hw hs.le) (Nat.cast_nonneg _), he]
  exact_mod_cast And.intro (site_bounds x).2.2.2.1 (site_bounds x).2.2.2.2.1

theorem raw_hi_pos (x : Spin) : 0 < ((data x).hi : ℝ) := by
  exact_mod_cast (site_bounds x).2.2.2.2.2.1

theorem gauge_pos (x : Spin) : 0 < gauge x := by
  refine div_pos ?_ (raw_hi_pos x)
  exact_mod_cast (site_bounds x).2.2.2.2.2.2.1

theorem mult_bound (x y : Spin) : mult x y ≤ w x * w y := by
  have h (a b : Spin) : mult a b ≤ ((data a).rad : ℝ) := by
    exact Nat.cast_le.mpr ((valid_row a).1 (data b) (List.get_mem _ _))
  have he : mult x y = mult y x := by rw [mult, mult, overlap_comm]
  have hn : 0 ≤ mult x y := Nat.cast_nonneg _
  rw [w, w, ← Real.sqrt_mul (by positivity), Real.le_sqrt hn (by positivity), sq]
  exact mul_le_mul (h x y) (he.le.trans (h y x)) hn (by positivity)

end PEPSProofs.BiasConstant.PartialSpin
