import PEPSProofs.CheckerboardArmRoot

/-! Sound real bounds for the white generation price grid (scale 10^13). -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

open CheckerboardStar

/-- Interpret a cell of the white generation grid as a real charge. -/
def cbCell (n : ℕ) : ℝ := (n : ℝ) / (Layout.unit : ℝ)

theorem cbCell_nonneg (n : ℕ) : 0 ≤ cbCell n := by
  exact div_nonneg (by positivity) (by positivity)

theorem cbCell_ceil (q : ℚ) : (q : ℝ) ≤ cbCell (Layout.ceil q) := by
  rcases le_total 0 q with h | h
  · have ht : (q : ℝ) ≤ (((Layout.ceil q : ℚ) / Layout.unit : ℚ) : ℝ) :=
      Rat.cast_le.mpr (scaledCeil_rounds_up h)
    simpa only [cbCell, Rat.cast_div, Rat.cast_natCast] using ht
  · exact (Rat.cast_nonpos.mpr h).trans (cbCell_nonneg _)

theorem cbCell_pos : 0 < (Layout.unit : ℝ) := by
  exact_mod_cast (show 0 < Layout.unit by decide)

theorem cbCell_add (x y : ℕ) : cbCell (x + y) = cbCell x + cbCell y := by
  simp only [cbCell, Nat.cast_add, add_div]

theorem cbCell_mul (x y : ℕ) : cbCell x * cbCell y ≤ cbCell (Layout.mul x y) := by
  have h : (x : ℝ) * y ≤ (Layout.unit : ℝ) * Layout.mul x y := by
    exact_mod_cast gridMul_rounds_up x y
  rw [cbCell, cbCell, cbCell, div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right cbCell_pos,
    div_le_iff₀ cbCell_pos, mul_comm _ (Layout.unit : ℝ)]
  exact h

theorem cbCell_sqrt (x : ℕ) : Real.sqrt (cbCell x) ≤ cbCell (Layout.sqrt x) := by
  have h : (x : ℝ) * Layout.unit ≤ (Layout.sqrt x : ℝ) * Layout.sqrt x := by
    exact_mod_cast gridRoot_rounds_up x
  refine Real.sqrt_le_iff.mpr ⟨cbCell_nonneg _, ?_⟩
  rw [pow_two, cbCell, cbCell, div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right cbCell_pos,
    le_div_iff₀ cbCell_pos]
  exact h

theorem cbCell_div (x d : ℕ) (hd : 0 < d) :
    cbCell x / d ≤ cbCell ((x + d - 1) / d) := by
  have h : (x : ℝ) ≤ (d : ℝ) * (((x + d - 1) / d : ℕ) : ℝ) := by
    exact_mod_cast Layout.div_rounds_up x d hd
  rw [cbCell, cbCell, div_right_comm, div_le_div_iff_of_pos_right cbCell_pos,
    div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ)), mul_comm _ (d : ℝ)]
  exact h

theorem cbCell_sum (xs : List ℕ) : cbCell xs.sum = (xs.map cbCell).sum := by
  induction xs with
  | nil => simp [cbCell]
  | cons a xs ih => simp only [List.sum_cons, List.map_cons, cbCell_add, ih]

theorem cbCell_min (x y : ℕ) : cbCell (min x y) = min (cbCell x) (cbCell y) := by
  simp only [cbCell, Nat.cast_min, min_div_div_right cbCell_pos.le]

theorem cbCell_twice (x : ℕ) : cbCell (2 * x) = 2 * cbCell x := by
  rw [two_mul, two_mul, cbCell_add]

theorem cbCell_rates (s t : ℕ) (hs : 0 < s) (ht : s + t < 4) :
    Layout.rates false s t = (matrixPrice false s t, scalarPrice false s t) ∧
    0 ≤ signedPrice false s t ∧ signedPrice false s t ≤ Layout.centered false s t := by
  have test : ∀ i j : Fin 4, 0 < i.val → i.val + j.val < 4 →
      Layout.rates false i.val j.val =
        (matrixPrice false i.val j.val, scalarPrice false i.val j.val) ∧
      0 ≤ signedPrice false i.val j.val ∧
      signedPrice false i.val j.val ≤ Layout.centered false i.val j.val := by decide +kernel
  exact test ⟨s, by omega⟩ ⟨t, by omega⟩ hs ht

theorem cbCell_linear (a : ℚ) (ha : 0 ≤ (a : ℝ)) {x : ℝ} {u : ℕ}
    (h : x ≤ cbCell u) : (a : ℝ) * x ≤ cbCell (Layout.mul (Layout.ceil a) u) := by
  exact (mul_le_mul_of_nonneg_left h ha).trans
    ((mul_le_mul_of_nonneg_right (cbCell_ceil a) (cbCell_nonneg u)).trans (cbCell_mul _ _))

theorem cbCell_cross (a b : ℚ) (k : ℕ) (ha : 0 ≤ (a : ℝ)) (hb : 0 ≤ (b : ℝ)) :
    min (Real.sqrt ((a : ℝ) * b)) (373 / (100 * (k : ℝ)) * a) ≤
      cbCell (min (Layout.sqrt (Layout.mul (Layout.ceil a) (Layout.ceil b)))
        (Layout.ceil ((373 / (100 * (k : ℚ))) * a))) := by
  rw [cbCell_min]
  refine min_le_min ?_ ?_
  · have h := mul_le_mul (cbCell_ceil a) (cbCell_ceil b) hb (ha.trans (cbCell_ceil a))
    exact (Real.sqrt_le_sqrt (h.trans (cbCell_mul _ _))).trans (cbCell_sqrt _)
  · have h := cbCell_ceil ((373 / (100 * (k : ℚ))) * a)
    push_cast at h
    exact h

def cbCellMixed (a b : ℚ) (k : ℚ) (u v : ℕ) :=
  let cross := min (Layout.sqrt (Layout.mul (Layout.ceil a) (Layout.ceil b)))
    (Layout.ceil ((373 / (100 * (k : ℚ))) * a))
  Layout.mul (Layout.ceil a) u + Layout.mul (Layout.ceil b) v +
    2 * Layout.mul cross (Layout.sqrt (Layout.mul u v))

theorem cbCell_white (s t u v : ℕ) {X Y : ℝ} (hx : 0 ≤ X)
    (hX : X ≤ cbCell u) (hY : Y ≤ cbCell v) :
    cbGenerationCharge false s t X Y ≤
      cbCell (cbCellMixed (matrixPrice false s t) (scalarPrice false s t) (2 * 6 ^ (s + t)) u v) := by
  have hk : (2 * 6 ^ (s + t) : ℚ) = (rows false s t : ℚ) := by
    simp [rows, physicalRows]
  rw [hk]
  let a := matrixPrice false s t
  let b := scalarPrice false s t
  let k := rows false s t
  have ha : 0 ≤ (a : ℝ) := (cbGeneration_prices_nonneg false s t).1
  have hb : 0 ≤ (b : ℝ) := (cbGeneration_prices_nonneg false s t).2
  have hc := cbCell_cross a b k ha hb
  have hprod := (mul_le_mul_of_nonneg_left hY hx).trans
    (mul_le_mul_of_nonneg_right hX (cbCell_nonneg v))
  have hr := (Real.sqrt_le_sqrt (hprod.trans (cbCell_mul u v))).trans (cbCell_sqrt _)
  simp only [cbGenerationCharge, Bool.false_eq_true, ite_false, cbCellMixed, cbCell_add, cbCell_twice]
  refine add_le_add (add_le_add (cbCell_linear a ha hX) (cbCell_linear b hb hY)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hc hr (Real.sqrt_nonneg _) (cbCell_nonneg _)).trans
    (cbCell_mul _ _)) (by norm_num)

def cbCellBranch (arms : ℕ) (far : ℚ) (row : Layout.Branch) : ℕ :=
  let norm := Layout.sqrt (Layout.matrix row) +
    ((Layout.emissions row).map fun e ↦ Layout.sqrt (Layout.mul e (Layout.ceil far))).sum
  let d := 6 ^ (arms - Layout.count row)
  (Layout.mul norm norm + d - 1) / d

theorem cbCell_emission {z : ℝ} {e : ℕ} {far : ℚ}
    (h : z ≤ cbCell e * (far : ℝ)) :
    Real.sqrt z ≤ cbCell (Layout.sqrt (Layout.mul e (Layout.ceil far))) := by
  have hp := mul_le_mul_of_nonneg_left (cbCell_ceil far) (cbCell_nonneg e)
  exact (Real.sqrt_le_sqrt (h.trans (hp.trans (cbCell_mul _ _)))).trans (cbCell_sqrt _)

theorem cbCell_branch_sum {n : ℕ} (emit : ℕ → ℕ) (emissions : List ℕ)
    {S : Fin n → ℝ} (e : Fin n → ℕ)
    (he : emissions.Perm (List.ofFn e)) (hs : ∀ i, S i ≤ cbCell (emit (e i))) :
    (∑ i, S i) ≤ cbCell (emissions.map emit).sum := by
  have h : (∑ i, S i) ≤ ∑ i, cbCell (emit (e i)) := Finset.sum_le_sum fun i _ ↦ hs i
  refine h.trans_eq ?_
  rw [(he.map emit).sum_eq, List.map_ofFn, cbCell_sum, List.map_ofFn, List.sum_ofFn]
  rfl

theorem cbCell_square {x : ℝ} (n d : ℕ) (hd : 0 < d)
    (hx : 0 ≤ x) (h : x ≤ cbCell n) :
    x ^ 2 / d ≤ cbCell ((Layout.mul n n + d - 1) / d) := by
  have hsq := mul_self_le_mul_self hx h
  rw [pow_two]
  exact (div_le_div_of_nonneg_right (hsq.trans (cbCell_mul n n))
    (Nat.cast_nonneg d)).trans (cbCell_div _ d hd)

theorem cbCell_branch {n : ℕ} (arms : ℕ) (far : ℚ) (row : Layout.Branch)
    {M : ℝ} {S : Fin n → ℝ} (e : Fin n → ℕ)
    (he : (Layout.emissions row).Perm (List.ofFn e))
    (hm : M ≤ cbCell (Layout.matrix row)) (hs : ∀ i, S i ≤ cbCell (e i) * (far : ℝ)) :
    (Real.sqrt M + ∑ i, Real.sqrt (S i)) ^ 2 /
        ((6 ^ (arms - Layout.count row) : ℕ) : ℝ) ≤ cbCell (cbCellBranch arms far row) := by
  let emit := fun x ↦ Layout.sqrt (Layout.mul x (Layout.ceil far))
  let norm := Layout.sqrt (Layout.matrix row) + ((Layout.emissions row).map emit).sum
  let d : ℕ := 6 ^ (arms - Layout.count row)
  have hsum := cbCell_branch_sum emit (Layout.emissions row) (S := fun i ↦ Real.sqrt (S i)) e he
    (fun i ↦ cbCell_emission (e := e i) (far := far) (hs i))
  have hnorm : Real.sqrt M + ∑ i, Real.sqrt (S i) ≤ cbCell norm := by
    unfold norm
    rw [cbCell_add]
    exact add_le_add ((Real.sqrt_le_sqrt hm).trans (cbCell_sqrt _)) hsum
  exact cbCell_square norm d (by unfold d; positivity) (add_nonneg (Real.sqrt_nonneg M)
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) hnorm

end PEPSProofs.ReadoutBorn
