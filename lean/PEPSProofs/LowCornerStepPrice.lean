import PEPSProofs.LowCornerStepBounds
import PEPSProofs.LowCornerStepWeights

/-! Summing over actual choices of input vertices and comparing the two
branches to the prices in the certificate. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} {c : Cut G} {x w : V} {J : Finset V} {E : Cut G → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem antidiagonal_map (m : Multiset V) (f : V → ℕ) :
    (m.map f).antidiagonal =
      m.antidiagonal.map (Prod.map (Multiset.map f) (Multiset.map f)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.antidiagonal_cons, ih, Multiset.map_add,
      Multiset.map_map]
    congr 1 <;> apply Multiset.map_congr rfl <;> rintro ⟨l,r⟩ _ <;> simp

omit [Fintype V] [DecidableEq V] in
private theorem powerset_val (s : Finset V) :
    s.powerset.val.map Finset.val = s.val.powerset := by
  rw [Finset.powerset]
  simp only [Multiset.map_pmap]
  exact (Multiset.pmap_eq_map _ id _ _).trans (Multiset.map_id _)

theorem price_sum (D p t : ℕ) (tail keep : Bool) (c : Cut G) (x : V) (b : Grades) :
    price D p t tail keep (legs c x) b =
      ∑ J ∈ (c.freshNeighbors x).powerset, mass D p (cutCount t) J.card *
        term D p tail keep b (coded c x (c.freshNeighbors x \ J)) (coded c x J) := by
  rw [price, legs, antidiagonal_map, Multiset.antidiagonal_eq_map_powerset, ← powerset_val]
  simp only [Multiset.map_map, Function.comp_apply, Prod.map_apply, Multiset.card_map,
    coded, Finset.sdiff_val]
  rfl

theorem fresh_mass_nonneg (grid : Grid G) (dims : Pair D p) (c : Cut G) (x : V)
    (hJ : J ∈ (c.freshNeighbors x).powerset) :
    0 ≤ (mass D p (cutCount (grade c x)) J.card : ℝ) := by
  have hs := Finset.card_le_card (Finset.mem_powerset.mp hJ)
  have hn := cutDegree_sum grid c x
  exact Rat.cast_nonneg.mpr ((coeff_nonneg dims (grade_le grid c x)).2.2.2 _
    (Finset.mem_range.mpr (by omega)))

theorem branch_nonneg (grid : Grid G) (dims : Pair D p) (bounds : LocalBounds D p w E)
    (hx : x ∈ sites c) (keep : Bool) : 0 ≤ branch D p c x keep E := by
  rw [branch, ← cutDegree_eq, ← cutCount_grade (cutDegree_pos hx)]
  exact Finset.sum_nonneg fun _ hJ ↦ mul_nonneg (fresh_mass_nonneg grid dims c x hJ)
    (bounds.nonneg _)

theorem branch_le (grid : Grid G) (dims : Pair D p) (hx : x ∈ sites c)
    {tail keep : Bool} {b : Grades} {C : ℝ}
    (hc : ∀ J ⊆ c.freshNeighbors x,
      E (c.child x J keep) ≤ C *
        (term D p tail keep b (coded c x (c.freshNeighbors x \ J)) (coded c x J) : ℝ)) :
    branch D p c x keep E ≤ C * (price D p (grade c x) tail keep (legs c x) b : ℝ) := by
  rw [branch, ← cutDegree_eq, ← cutCount_grade (cutDegree_pos hx), price_sum, Rat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  rw [Rat.cast_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc J (Finset.mem_powerset.mp hJ))
    (fresh_mass_nonneg grid dims c x hJ)

theorem branch_bounds (grid : Grid G) (dims : Pair D p) (bounds : LocalBounds D p w E)
    (hx : x ∈ sites c) {tail : Bool} {b : Grades} {s : ℚ}
    (hlo : 0 < lower D (grade c x) tail (legs c x)) (hs : lower D (grade c x) tail (legs c x) ≤ s)
    (hc : ∀ m : Grades, (∀ z ∈ m, z ≤ 4) →
      factor D (m + labels c (remote c x)) ≤ s * cap D tail b m)
    {K : ℝ} (hK : 0 ≤ K) (ih : ∀ J keep, E (c.child x J keep) ≤ K * (weight D p (c.child x J keep) : ℝ)) :
    branch D p c x true E ≤ K * (s : ℝ) * (product D p c (c.spectatorSites x) : ℝ) *
      (price D p (grade c x) tail true (legs c x) b : ℝ) ∧
    branch D p c x false E ≤ K * (s : ℝ) *
      ((price D p (grade c x) tail false (legs c x) b / lower D (grade c x) tail (legs c x) : ℚ) : ℝ) := by
  constructor
  · refine branch_le grid dims hx ?_
    intro J hJ
    refine (ih J true).trans ((mul_le_mul_of_nonneg_left
      (Rat.cast_le (K := ℝ) |>.mpr (matrix_weight grid dims hx hJ hc)) hK).trans_eq ?_)
    push_cast
    ring
  · let l := lower D (grade c x) tail (legs c x)
    let u := price D p (grade c x) tail false (legs c x) b
    have h : branch D p c x false E ≤ K * (u : ℝ) := by
      refine branch_le grid dims hx ?_
      intro J hJ
      simpa only [scalar_weight D p grid hx hJ tail b] using ih J false
    have h0 := branch_nonneg grid dims bounds hx false
    have hl : 0 < (l : ℝ) := Rat.cast_pos.mpr hlo
    have hl' : (l : ℝ) ≤ s := Rat.cast_le.mpr hs
    change branch D p c x false E ≤ K * s * ((u / l : ℚ) : ℝ)
    rw [Rat.cast_div, ← mul_div_assoc, le_div_iff₀ hl]
    exact (mul_le_mul_of_nonneg_left hl' h0).trans
      ((mul_le_mul_of_nonneg_right h (hl.le.trans hl')).trans_eq (by ring))

/-- Convert the checked slack into the original unsquared comparison. -/
theorem contact_real {t : ℕ} {tail : Bool} {a b : Grades}
    (dims : Pair D p) (ht : t ≤ 4) (h : contactCheck D p t tail a b) :
    let k := rows D p t
    let v : ℝ := price D p t tail true a b
    let u : ℝ := ((price D p t tail false a b / lower D t tail a : ℚ) : ℝ)
    (matrixCoeff k : ℝ) * v + (scalarCoeff k : ℝ) * u +
      (mixedCoeff k : ℝ) * Real.sqrt (v * u) ≤
        (rate : ℝ) * (cap D tail b (t ::ₘ oldGrades a) : ℝ) := by
  let k := rows D p t
  let v := price D p t tail true a b
  let u := price D p t tail false a b / lower D t tail a
  let goal := rate * cap D tail b (t ::ₘ oldGrades a)
  let slack := goal - matrixCoeff k * v - scalarCoeff k * u
  have hs : (0 : ℝ) ≤ slack := Rat.cast_nonneg.mpr h.1
  have hh : (mixedCoeff k : ℝ) ^ 2 * ((v : ℝ) * (u : ℝ)) ≤ (slack : ℝ) ^ 2 := by
    exact_mod_cast (show mixedCoeff k ^ 2 * (v * u) ≤ slack ^ 2 from h.2)
  have hn : (0 : ℝ) ≤ mixedCoeff k := Rat.cast_nonneg.mpr (coeff_nonneg dims ht).2.2.1
  have hm := (Real.sqrt_le_iff.mpr ⟨hs, hh⟩)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn] at hm
  dsimp only [slack, goal] at hm
  push_cast only [Rat.cast_sub, Rat.cast_mul] at hm
  change (matrixCoeff k : ℝ) * (v : ℝ) + (scalarCoeff k : ℝ) * (u : ℝ) +
    (mixedCoeff k : ℝ) * Real.sqrt ((v : ℝ) * (u : ℝ)) ≤
      (rate : ℝ) * (cap D tail b (t ::ₘ oldGrades a) : ℝ)
  linarith only [hm]

private theorem mixed_comparison {V U f h K A B C v u target : ℝ}
    (hv0 : 0 ≤ V) (hu0 : 0 ≤ U) (hf : 0 ≤ f) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hv : V ≤ K * h * v) (hu : U ≤ K * u)
    (hcert : A * v + B * u + C * Real.sqrt (v * u) ≤ target) :
    f * A * V + f * B * h * U + f * C * Real.sqrt (V * h * U) ≤
      f * (K * h) * target := by
  have hm : Real.sqrt (V * h * U) ≤ K * h * Real.sqrt (v * u) := by
    have he : V * h * U ≤ (K * h) ^ 2 * (v * u) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hv hh) hu hu0
        (mul_nonneg (hv0.trans hv) hh)).trans_eq (by ring)
    simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hK hh)] using
      Real.sqrt_le_sqrt he
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (mul_nonneg hf ha))
    (mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hf hb) hh)))
      (mul_le_mul_of_nonneg_left hm (mul_nonneg hf hc))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcert
    (mul_nonneg hf (mul_nonneg hK hh)))
  ring

theorem contact_step (grid : Grid G) (dims : Pair D p) (bounds : LocalBounds D p w E)
    (hfar : c.Far w 2) (hx : x ∈ sites c) (hm : MaxGrade c x)
    (hf : (c.freshNeighbors x).Nonempty)
    (checked : ∀ t ≤ 3, checkGrade D p t = true)
    {K : ℝ} (hK : 0 ≤ K)
    (ih : ∀ J keep, E (c.child x J keep) ≤ K * (weight D p (c.child x J keep) : ℝ)) :
    E c ≤ (rate : ℝ) * K * (weight D p c : ℝ) := by
  have hn := cutCount_grade (cutDegree_pos hx)
  have hd := cutDegree_sum grid c x
  have ht : grade c x ≤ 3 := by
    have h := Finset.card_pos.mpr hf
    unfold cutCount at hn
    omega
  have ha : (legs c x).card = 4 - cutCount (grade c x) := by
    rw [legs, Multiset.card_map, hn]
    change (c.freshNeighbors x).card = 4 - cutDegree c x
    omega
  have hz : ∀ z ∈ legs c x, z ≤ legLimit (grade c x) := by
    intro z h
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp h
    exact code_bound grid hx hm hv
  have hb : ∀ z ∈ labels c (remote c x), z ≤ grade c x := by
    intro z h
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp h
    exact hm _ (remote_data hv).2.1
  obtain ⟨tail,b,s,hcert,hlo,hs,he,hcap⟩ :=
    envelope dims ha hz (legs_fit grid hx) ht hb (checked _ ht)
  have h4 := grade_le grid c x
  obtain ⟨hA,hB,hC,_⟩ := coeff_nonneg dims h4
  obtain ⟨hV,hU⟩ := branch_bounds grid dims bounds hx hlo hs hcap hK ih
  have hp := product_pos grid dims (c := c) (s := c.spectatorSites x)
    (fun _ hv ↦ (mem_spectator.mp hv).2)
  have hmix := mixed_comparison
    (branch_nonneg grid dims bounds hx true) (branch_nonneg grid dims bounds hx false)
    (Rat.cast_nonneg.mpr (local_bounds grid dims hx).1.le)
    (Rat.cast_nonneg.mpr hp.le) (mul_nonneg hK (Rat.cast_nonneg.mpr (hlo.le.trans hs)))
    (Rat.cast_nonneg.mpr hA) (Rat.cast_nonneg.mpr hB) (Rat.cast_nonneg.mpr hC)
    hV hU (contact_real dims h4 hcert)
  refine (bounds.contact c x hfar (mem_sites.mp hx) hf).trans ?_
  refine le_trans (le_of_eq ?_) (hmix.trans_eq ?_)
  · dsimp only [mixedCoeff, matrixCoeff, scalarCoeff, rows, product, localHaar]
    rw [hn, cutDegree_eq]
    push_cast
    ring
  · rw [root_weight D p grid hx, ← he]
    push_cast
    ring

end PEPSProofs.LowCorner
