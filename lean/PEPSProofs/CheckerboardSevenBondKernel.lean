import PEPSProofs.CheckerboardSevenBondChain

/-! Exact alternating strip probabilities. An unconstrained ternary digit
accepts either binary value. The end weight is the chance of the middle column. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

abbrev Column (h : ℕ) := Fin h → Fin 2
abbrev Observation (h : ℕ) := Fin h → Fin 3

/-- Row normalization is performed separately for each color and state. -/
structure StripKernel (h : ℕ) where
  height : 1 ≤ h ∧ h ≤ 3
  prob : Bool → Column h → Column h → ℝ
  pos : ∀ c x y, 0 < prob c x y
  total : ∀ c x, ∑ y, prob c x y = 1

variable {h : ℕ}

def agrees (a : Observation h) (x : Column h) : Prop :=
  ∀ i, a i = 2 ∨ a i = (x i).castSucc

def compatibleSet (a : Observation h) := Finset.univ.filter (agrees a)

def observe (h : ℕ) (w : ReadoutEightWindow) (j : Fin 3) : Observation h :=
  fun i ↦ w ⟨(3 * i.val + j.val) % 9, Nat.mod_lt _ (by decide)⟩

theorem compatible_nonempty (a : Observation h) : (compatibleSet a).Nonempty := by
  let x : Column h := fun i ↦ if a i = 1 then 1 else 0
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
  have hbit : ∀ u : Fin 3, u = 2 ∨ u = (if u = 1 then (1 : Fin 2) else 0).castSucc := by decide
  exact hbit (a i)

theorem free_compatible : compatibleSet (fun _ : Fin h ↦ 2) = Finset.univ := by
  ext x
  simp [compatibleSet, agrees]

def normalizeStrip (hh : 1 ≤ h ∧ h ≤ 3) (m : Bool → Column h → Column h → ℕ)
    (hm : ∀ c x y, 0 < m c x y) : StripKernel h where
  height := hh
  prob c x y := (m c x y : ℝ) / ∑ z, (m c x z : ℝ)
  pos c x y := div_pos (by exact_mod_cast hm c x y)
    (Finset.sum_pos (fun z _ ↦ by exact_mod_cast hm c x z) Finset.univ_nonempty)
  total c x := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt
      (Finset.sum_pos (fun z _ ↦ by exact_mod_cast hm c x z) Finset.univ_nonempty))

variable (p : StripKernel h)

def endWeight (p : StripKernel h) (c : Bool) (x : Column h) (b : Observation h) : ℝ :=
  ∑ y ∈ compatibleSet b, p.prob c x y

theorem endWeight_pos (c : Bool) (x : Column h) (b : Observation h) :
    0 < endWeight p c x b :=
  Finset.sum_pos (fun y _ ↦ p.pos c x y) (compatible_nonempty b)

theorem endWeight_le (c : Bool) (x : Column h) (b : Observation h) :
    endWeight p c x b ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg (fun y ↦ (p.pos c x y).le)).trans_eq (p.total c x)

theorem endWeight_free (c : Bool) (x : Column h) :
    endWeight p c x (fun _ ↦ 2) = 1 := by
  rw [endWeight, free_compatible, p.total]

def nextProbability (p : StripKernel h) (c : Bool) (b t : Observation h) (x : Column h) :=
  (∑ y ∈ compatibleSet b, p.prob c x y * endWeight p (!c) y t) / endWeight p c x b

theorem next_bounds (c : Bool) (b t : Observation h) (x : Column h) :
    0 < nextProbability p c b t x ∧ nextProbability p c b t x ≤ 1 := by
  have hp := endWeight_pos p c x b
  refine ⟨div_pos (Finset.sum_pos (fun y _ ↦ mul_pos (p.pos c x y)
    (endWeight_pos p (!c) y t)) (compatible_nonempty b)) hp, (div_le_one hp).mpr ?_⟩
  exact Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right (p.pos c x y).le
    (endWeight_le p (!c) y t)

def minProbability (p : StripKernel h) (c : Bool) (a b t : Observation h) :=
  (compatibleSet a).inf' (compatible_nonempty a) (nextProbability p c b t)

theorem min_bounds (c : Bool) (a b t : Observation h) :
    0 < minProbability p c a b t ∧ minProbability p c a b t ≤ 1 := by
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_inf' (compatible_nonempty a) (nextProbability p c b t)
  rw [minProbability, he]
  exact next_bounds p c b t x

theorem min_free (c : Bool) (a b : Observation h) :
    minProbability p c a b (fun _ ↦ 2) = 1 := by
  obtain ⟨x, _, he⟩ := Finset.exists_mem_eq_inf' (compatible_nonempty a)
    (nextProbability p c b (fun _ ↦ 2))
  rw [minProbability, he, nextProbability]
  simp only [endWeight_free, mul_one]
  exact div_self (endWeight_pos p c x b).ne'

/-- Exact score before the checker's downward logarithm rounding. -/
def stripLog (p : StripKernel h) (c : Bool) (w : ReadoutEightWindow) : ℝ :=
  Real.log (minProbability p c (observe h w 0) (observe h w 1) (observe h w 2)) / h

theorem stripLog_exp (c : Bool) (w : ReadoutEightWindow) :
    Real.exp (h * stripLog p c w) =
      minProbability p c (observe h w 0) (observe h w 1) (observe h w 2) := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt p.height.1)
  rw [stripLog, mul_div_cancel₀ _ hh, Real.exp_log (min_bounds p _ _ _ _).1]

theorem stripLog_free (c : Bool) : stripLog p c (fun _ ↦ 2) = 0 := by
  change Real.log (minProbability p c _ _ (fun _ ↦ 2)) / h = 0
  rw [min_free, Real.log_one, zero_div]

theorem end_transfer (c : Bool) (a b t : Observation h) {x : Column h}
    (hx : x ∈ compatibleSet a) :
    endWeight p c x b * minProbability p c a b t ≤
      ∑ y ∈ compatibleSet b, p.prob c x y * endWeight p (!c) y t := by
  rw [mul_comm]
  exact (le_div_iff₀ (endWeight_pos p c x b)).mp
    (Finset.inf'_le (nextProbability p c b t) hx)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
