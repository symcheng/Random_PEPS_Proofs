import PEPSProofs.PrefixRadius
import PEPSProofs.TorusPrefixGeometry
import TNLean.PEPS.TorusSingletonRegion
import Mathlib.Tactic

/-! The logarithmic truncation argument in the proof of `bias:thm:constant`.
The input is the decay of the mean absolute log cross-ratio in
`bias:prop:partialsix`. The set function is the normalized contraction with
product tensors at the inactive sites. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected torusGraph_adj_right torusGraph_adj_up)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private theorem line_dist (f : ℤ → TorusVertex L L)
    (hadj : ∀ i, (torusGraph L L).Adj (f i) (f (i + 1))) (z : ℤ) :
    (torusGraph L L).dist (f 0) (f z) ≤ z.natAbs := by
  have hc : (torusGraph L L).Connected := torusGraph_connected
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    refine (hc.dist_triangle (v := f n)).trans ?_
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hadj _)]
    omega
  | pred n ih =>
    have ha : (torusGraph L L).Adj (f (-(n : ℤ))) (f (-n - 1)) := by
      simpa using (hadj (-(n : ℤ) - 1)).symm
    refine (hc.dist_triangle (v := f (-n))).trans ?_
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha]
    omega

theorem displacement_dist (v : TorusVertex L L) (a b : ℤ) :
    (torusGraph L L).dist v (v.1 + a, v.2 + b) ≤ a.natAbs + b.natAbs := by
  have hc : (torusGraph L L).Connected := torusGraph_connected
  refine (hc.dist_triangle (v := (v.1 + a, v.2))).trans (Nat.add_le_add ?_ ?_)
  · have h := line_dist (L := L) (fun n ↦ (v.1 + n, v.2))
      (fun n ↦ by simpa only [Int.cast_add, Int.cast_one, ← add_assoc] using
        torusGraph_adj_right (v.1 + (n : ZMod L)) v.2) a
    simpa using h
  · have h := line_dist (L := L) (fun n ↦ (v.1 + a, v.2 + n))
      (fun n ↦ by simpa only [Int.cast_add, Int.cast_one, ← add_assoc] using
        torusGraph_adj_up (v.1 + (a : ZMod L)) (v.2 + (n : ZMod L))) b
    simpa using h

private def diamond (d : ℕ) (p : Fin 4 × ℕ) : ℤ × ℤ :=
  let j : ℤ := p.2
  match p.1 with
  | 0 => (d - j, j)
  | 1 => (-j, d - j)
  | 2 => (j - d, -j)
  | 3 => (j, j - d)

private theorem diamond_covers {a b : ℤ} {d : ℕ}
    (hd : 0 < d) (h : a.natAbs + b.natAbs = d) :
    ∃ i : Fin 4, ∃ j < d, diamond d (i, j) = (a, b) := by
  by_cases ha : 0 < a
  · by_cases hb : 0 ≤ b
    · exact ⟨0, b.natAbs, by omega, by simp only [diamond, Prod.mk.injEq]; omega⟩
    · exact ⟨3, a.natAbs, by omega, by simp only [diamond, Prod.mk.injEq]; omega⟩
  · by_cases hb : 0 < b
    · exact ⟨1, a.natAbs, by omega, by simp only [diamond, Prod.mk.injEq]; omega⟩
    · by_cases ha' : a = 0
      · exact ⟨3, 0, hd, by simp only [diamond, Prod.mk.injEq]; omega⟩
      · exact ⟨2, b.natAbs, by omega, by simp only [diamond, Prod.mk.injEq]; omega⟩

/-- A sphere around a torus vertex has at most `4d` sites, even when
different shortest integer lifts project to the same site. -/
theorem sphere_card_le (v : TorusVertex L L) {d : ℕ} (hd : 0 < d) :
    (Finset.univ.filter fun w ↦ (torusGraph L L).dist v w = d).card ≤ 4 * d := by
  let hc : (torusGraph L L).Connected := torusGraph_connected
  let f (p : Fin 4 × ℕ) : TorusVertex L L := (v.1 + (diamond d p).1, v.2 + (diamond d p).2)
  let P := (Finset.univ : Finset (Fin 4)) ×ˢ Finset.range d
  have hs : (Finset.univ.filter fun w ↦ (torusGraph L L).dist v w = d) ⊆ P.image f := by
    intro w hw
    have hdist := (Finset.mem_filter.mp hw).2
    obtain ⟨path, hlen⟩ := hc.exists_walk_length_eq_dist v w
    obtain ⟨a, b, hle, hw'⟩ := torus_walk_integer_displacement path
    have heq : a.natAbs + b.natAbs = d := by
      rw [hlen, hdist] at hle
      exact le_antisymm hle (by rw [← hdist, hw']; exact displacement_dist v a b)
    obtain ⟨i, j, hj, h⟩ := diamond_covers hd heq
    exact Finset.mem_image.mpr ⟨(i, j), by simp [P, hj], by simp only [f, h]; exact hw'.symm⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (by simp [P]))

/-- The sphere tail from `bias:thm:constant`, with `C⋆ N` factored out. -/
def shellTail (r : ℕ) : ℝ :=
  4 * (499 / 500 : ℝ) ^ r *
    (((r : ℝ) + 1) / (1 - 499 / 500) + (499 / 500) / (1 - 499 / 500) ^ 2)

private theorem shellTail_eq (r : ℕ) :
    shellTail r = 4 * (499 / 500 : ℝ) ^ r * (500 * r + 250000) := by
  unfold shellTail
  ring

private theorem shellTail_nonneg (r : ℕ) : 0 ≤ shellTail r := by
  rw [shellTail_eq]
  positivity

private theorem shellTail_step (d : ℕ) :
    (4 : ℝ) * (d + 1) * (499 / 500 : ℝ) ^ (d + 1) ≤ shellTail d - shellTail (d + 1) := by
  calc
    _ ≤ (4 : ℝ) * (d + 1) * (499 / 500 : ℝ) ^ d := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (by norm_num)) (by positivity)
    _ = _ := by rw [shellTail_eq, shellTail_eq, pow_succ]; push_cast; ring

/-- Sum the mean-decay weights over any subset outside the retained ball.
The argument uses finite shells and discards the final nonnegative tail. -/
theorem exterior_sum_le (v : TorusVertex L L) (S : Finset (TorusVertex L L)) (r : ℕ)
    (hS : ∀ w ∈ S, r < (torusGraph L L).dist v w) :
    ∑ w ∈ S, (499 / 500 : ℝ) ^ (torusGraph L L).dist v w ≤ shellTail r := by
  let g (w : TorusVertex L L) := (torusGraph L L).dist v w - (r + 1)
  let n := S.sup g + 1
  have hm (w) (hw : w ∈ S) : g w ∈ Finset.range n :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (shellTail (r + i) - shellTail (r + i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      let T := S.filter fun w ↦ g w = i
      have hdist (w) (hw : w ∈ T) : (torusGraph L L).dist v w = r + i + 1 := by
        obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hw
        have := hS w hmem
        dsimp only [g] at he
        omega
      have hcard : T.card ≤ 4 * (r + i + 1) :=
        (Finset.card_le_card (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          hdist w hw⟩)).trans (sphere_card_le v (Nat.succ_pos _))
      calc
        _ = ∑ _w ∈ T, (499 / 500 : ℝ) ^ (r + i + 1) :=
          Finset.sum_congr rfl fun w hw ↦ by rw [hdist w hw]
        _ ≤ (4 : ℝ) * ((r + i : ℕ) + (1 : ℝ)) * (499 / 500 : ℝ) ^ (r + i + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ _ := shellTail_step (r + i)
    _ = shellTail r - shellTail (r + n) := by
      simpa only [Nat.add_zero, Nat.add_assoc] using
        Finset.sum_range_sub' (fun i ↦ shellTail (r + i)) n
    _ ≤ _ := sub_le_self _ (shellTail_nonneg _)

/-- The finite stopping test in the manuscript, for a fixed integer
`C ≥ Cρ`. The selected radius does not depend on the bias. -/
def radiusTest (N C r : ℕ) (ε η : ℝ) : Prop :=
  (N : ℝ) * C * shellTail r ≤ ε * η / 2

/-- For rational tolerances the test uses only rational arithmetic. -/
theorem radiusTest_rat (N C r : ℕ) (ε η : ℚ) :
    radiusTest N C r ε η ↔
      (N : ℚ) * C * (4 * (499 / 500 : ℚ) ^ r * (500 * r + 250000)) ≤ ε * η / 2 := by
  unfold radiusTest
  rw [shellTail_eq, ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

/-- The decay rate is fixed once and for all, even when `κ` varies. -/
def rate : ℝ := -Real.log (499 / 500)

theorem rate_pos : 0 < rate :=
  neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

private theorem shellTail_envelope (r : ℕ) :
    2 * shellTail r ≤ 500000 * ((4 + 8 / (Real.exp 1 * rate)) * Real.exp (-rate * r / 2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cavity_radius_envelope rate_pos (Nat.cast_nonneg r)) (by norm_num))
  have hexp : Real.exp (-rate * r) = (499 / 500 : ℝ) ^ r := by
    rw [rate, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [shellTail_eq, hexp]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
    (show 0 ≤ (499 / 500 : ℝ) ^ r by positivity)]

/-- The test succeeds by the given logarithmic radius. No logarithms need
to be evaluated when searching for the first successful radius. -/
theorem radiusTest_prefixRadius {N C : ℕ} (hN : 0 < N) (hC : 0 < C) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    radiusTest N C (prefixRadius N (500000 * C) rate ε η) ε η := by
  let r := prefixRadius N (500000 * C) rate ε η
  have hβ := rate_pos
  have hA : 0 < (N : ℝ) * (500000 * C) * (4 + 8 / (Real.exp 1 * rate)) := by positivity
  have hB : 0 < η * Real.log (1 + ε) := mul_pos hη (Real.log_pos (by linarith))
  have hbound := cavity_radius_budget hA hB hβ
    (prefixRadius_ge_threshold N (500000 * C) rate ε η)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ = (N : ℝ) * C * (2 * shellTail r) := by dsimp only [r]; ring
    _ ≤ (N : ℝ) * C * (500000 * ((4 + 8 / (Real.exp 1 * rate)) *
        Real.exp (-rate * r / 2))) := mul_le_mul_of_nonneg_left (shellTail_envelope r) (by positivity)
    _ = (N : ℝ) * (500000 * C) * (4 + 8 / (Real.exp 1 * rate)) *
        Real.exp (-rate * r / 2) := by ring
    _ ≤ η * Real.log (1 + ε) := hbound
    _ ≤ ε * η := by
      rw [mul_comm ε]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hη.le

/-- At the first positive radius passing the rational test, every bound
exponential in a linear function of the radius is polynomial in `N/(εη)`.
This converts an arithmetic bound, without assuming an evaluator for `F`. -/
theorem first_radius_power_le {N C r : ℕ} (hN : 0 < N) (hC : 0 < C) {ε η d : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hfirst : ∀ s : ℕ, 0 < s → radiusTest N C s ε η → r ≤ s)
    (hd : 1 ≤ d) (a b : ℕ) :
    d ^ (a * r + b) ≤
      (d ^ (a + b) * prefixRadiusFactor (500000 * C) rate ^ (2 * a * Real.log d / rate)) *
        ((N : ℝ) / (ε * η)) ^ (2 * a * Real.log d / rate) := by
  have hr := hfirst _ (prefixRadius_pos _ _ _ _ _) (radiusTest_prefixRadius hN hC hε hη)
  exact (pow_le_pow_right₀ hd (Nat.add_le_add_right (Nat.mul_le_mul_left a hr) b)).trans
    (prefix_radius_power_le hN (by positivity) rate_pos hε hε1 hη hη1 hd a b)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ratio for inserting `v` into the active set `U`. -/
def insertion (F : Finset (TorusVertex L L) → ℝ) (v : TorusVertex L L)
    (U : Finset (TorusVertex L L)) : ℝ :=
  F (insert v U) / F U

/-- Two-hole cross-ratio with the product background. -/
def crossRatio (F : Finset (TorusVertex L L) → ℝ) (U : Finset (TorusVertex L L))
    (v w : TorusVertex L L) : ℝ :=
  F (insert v (insert w U)) * F U / (F (insert v U) * F (insert w U))

/-- The probabilistic input of `bias:prop:partialsix` at `ρ = 499/500`,
including integrability of the random logarithm. -/
def LogDecay (μ : Measure Ω) (F : Ω → Finset (TorusVertex L L) → ℝ) (C : ℕ) : Prop :=
  ∀ (U : Finset (TorusVertex L L)) (v w : TorusVertex L L), v ≠ w → v ∉ U → w ∉ U →
    Integrable (fun x ↦ Real.log (crossRatio (F x) U v w)) μ ∧
      (∫ x, |Real.log (crossRatio (F x) U v w)| ∂μ) ≤
        C * (499 / 500 : ℝ) ^ (torusGraph L L).dist v w

variable {μ : Measure Ω} {F : Ω → Finset (TorusVertex L L) → ℝ} {C : ℕ}

omit [NeZero L] [Fact (2 < L)] [Fact (1 < L)] in
/-- Restore a disjoint set of omitted sites one at a time. No independence
between the cross-ratios is required. -/
theorem insertion_log_bound_of_cost (hpos : ∀ᵐ x ∂μ, ∀ U, 0 < F x U)
    (v : TorusVertex L L) (cost : TorusVertex L L → ℝ)
    (hdecay : ∀ (T : Finset (TorusVertex L L)) (w : TorusVertex L L), v ≠ w → v ∉ T → w ∉ T →
      Integrable (fun x ↦ Real.log (crossRatio (F x) T v w)) μ ∧
        (∫ x, |Real.log (crossRatio (F x) T v w)| ∂μ) ≤ cost w)
    (U S : Finset (TorusVertex L L))
    (hv : v ∉ U) (hs : v ∉ S) (hdis : Disjoint S U) :
    let err (x : Ω) := Real.log (insertion (F x) v U) -
      Real.log (insertion (F x) v (U ∪ S))
    Integrable err μ ∧ (∫ x, |err x| ∂μ) ≤
      ∑ w ∈ S, cost w := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert w S hw ih =>
    have hne : v ≠ w := fun h ↦ hs (Finset.mem_insert.mpr (Or.inl h))
    have hs' : v ∉ S := fun h ↦ hs (Finset.mem_insert_of_mem h)
    obtain ⟨hwU, hd⟩ := Finset.disjoint_insert_left.mp hdis
    obtain ⟨hInt, hSum⟩ := ih hs' hd
    obtain ⟨hQ, hBound⟩ := hdecay (U ∪ S) w hne
      (by simp [hv, hs']) (by simp [hwU, hw])
    let E (x : Ω) := Real.log (insertion (F x) v U) -
      Real.log (insertion (F x) v (U ∪ S))
    let Q (x : Ω) := Real.log (crossRatio (F x) (U ∪ S) v w)
    intro err
    have heq : (fun x ↦ E x - Q x) =ᵐ[μ] err := by
      filter_upwards [hpos] with x hx
      dsimp only [err, E, Q, insertion, crossRatio]
      rw [Finset.union_insert, log_cross_ratio (hx _).ne' (hx _).ne' (hx _).ne' (hx _).ne']
      ring
    have hI : Integrable err μ := (hInt.sub hQ).congr heq
    refine ⟨hI, ?_⟩
    calc
      _ ≤ ∫ x, |E x| + |Q x| ∂μ := by
        apply integral_mono_ae hI.abs (hInt.abs.add hQ.abs)
        filter_upwards [heq] with x hx
        rw [← hx]
        exact abs_sub _ _
      _ = (∫ x, |E x| ∂μ) + ∫ x, |Q x| ∂μ := integral_add hInt.abs hQ.abs
      _ ≤ _ := by
        rw [Finset.sum_insert hw, add_comm (cost w)]
        exact add_le_add hSum hBound

omit [Fact (2 < L)] in
/-- Restore a disjoint set of omitted sites one at a time. No independence
between the cross-ratios is required. -/
theorem insertion_log_bound (hpos : ∀ᵐ x ∂μ, ∀ U, 0 < F x U)
    (hdecay : LogDecay μ F C) (v : TorusVertex L L) (U S : Finset (TorusVertex L L))
    (hv : v ∉ U) (hs : v ∉ S) (hdis : Disjoint S U) :
    let err (x : Ω) := Real.log (insertion (F x) v U) -
      Real.log (insertion (F x) v (U ∪ S))
    Integrable err μ ∧ (∫ x, |err x| ∂μ) ≤
      (C : ℝ) * ∑ w ∈ S, (499 / 500 : ℝ) ^ (torusGraph L L).dist v w := by
  simpa only [Finset.mul_sum] using insertion_log_bound_of_cost hpos v
    (fun w ↦ C * (499 / 500 : ℝ) ^ (torusGraph L L).dist v w) (fun T ↦ hdecay T v) U S hv hs hdis

/-- The mean log error at one site, with the exact factor in the
manuscript after summing over the exterior. -/
theorem prefix_log_bound (hpos : ∀ᵐ x ∂μ, ∀ U, 0 < F x U)
    (hdecay : LogDecay μ F C) (i : Fin (L * L)) (r : ℕ) :
    let v := (rowMajorIndex L).symm i
    let err (x : Ω) := Real.log (insertion (F x) v (localRowMajorPrefix i r)) -
      Real.log (insertion (F x) v (rowMajorPrefix L i))
    Integrable (fun x ↦ |err x|) μ ∧ (∫ x, |err x| ∂μ) ≤ C * shellTail r := by
  intro v err
  let U := localRowMajorPrefix i r
  let S := rowMajorPrefix L i \ torusPrefixBall v r
  have hv : v ∉ S := fun h ↦ root_not_mem_rowMajorPrefix L i (Finset.mem_sdiff.mp h).1
  have hd : Disjoint S U := Finset.disjoint_left.mpr fun _ hw hu ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hu).2
  have he : U ∪ S = rowMajorPrefix L i := by
    ext w
    simp only [U, S, localRowMajorPrefix, v, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  obtain ⟨hi, hb⟩ := insertion_log_bound hpos hdecay v U S
    (root_not_mem_localRowMajorPrefix i r) hv hd
  rw [he] at hi hb
  refine ⟨hi.abs, hb.trans (mul_le_mul_of_nonneg_left (exterior_sum_le v S r ?_) (by positivity))⟩
  intro w hw
  have h : ¬ (torusGraph L L).edist v w ≤ r := by
    simpa [torusPrefixBall] using (Finset.mem_sdiff.mp hw).2
  have hc : (torusGraph L L).Connected := torusGraph_connected
  rw [← (hc.preconnected v w).coe_dist_eq_edist] at h
  exact_mod_cast lt_of_not_ge h

/-- The local product in `bias:thm:constant` with exact contraction at
`4r ≥ L`. For the original parameterization, `scale = (32 |μ|²)^(L*L)`. -/
def estimate (F : Finset (TorusVertex L L) → ℝ) (scale : ℝ) (r : ℕ) : ℝ :=
  if useLocalPrefix L r then
    scale * ∏ i : Fin (L * L),
      insertion F ((rowMajorIndex L).symm i) (localRowMajorPrefix i r)
  else scale * F Finset.univ

omit [Fact (1 < L)] [Fact (2 < L)] in
private theorem exact_product (F : Finset (TorusVertex L L) → ℝ) (scale : ℝ)
    (hempty : F ∅ = 1) (hpos : ∀ U, 0 < F U) :
    scale * (∏ i : Fin (L * L), insertion F ((rowMajorIndex L).symm i) (rowMajorPrefix L i)) =
      scale * F Finset.univ := by
  rw [← rowMajorPrefix_full L]
  simp only [insertion, ← rowMajorPrefix_succ]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ F (rowMajorPrefix L (i + 1)) / F (rowMajorPrefix L i))]
  exact cavity_telescoping (fun i ↦ F (rowMajorPrefix L i)) _ _
    (by rw [rowMajorPrefix_zero]; exact hempty) (fun i _ ↦ (hpos _).ne')

variable [IsProbabilityMeasure μ] {scale ε η : ℝ}

/-- The rational radius criterion controls the failure probability.
The common positive scale cancels in the relative error. -/
theorem failure_le_of_radiusTest (hpos : ∀ᵐ x ∂μ, ∀ U, 0 < F x U)
    (hempty : ∀ᵐ x ∂μ, F x ∅ = 1) (hdecay : LogDecay μ F C)
    (hscale : 0 < scale) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) {r : ℕ}
    (hr : radiusTest (L * L) C r ε η) :
    μ.real {x | |estimate (F x) scale r - scale * F x Finset.univ| >
      ε * (scale * F x Finset.univ)} ≤ η := by
  let I := (Finset.univ : Finset (Fin (L * L)))
  let R (i : Fin (L * L)) (x : Ω) :=
    insertion (F x) ((rowMajorIndex L).symm i) (rowMajorPrefix L i)
  let R' (i : Fin (L * L)) (x : Ω) :=
    insertion (F x) ((rowMajorIndex L).symm i) (localRowMajorPrefix i r)
  have hpositive : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 < R i x ∧ 0 < R' i x := by
    filter_upwards [hpos] with x hx i _
    exact ⟨div_pos (hx _) (hx _), div_pos (hx _) (hx _)⟩
  have hbudget : (∑ _i ∈ I, (C : ℝ) * shellTail r) ≤ η * Real.log (1 + ε) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    exact le_trans hr (calc
      ε * η / 2 = η * (ε / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (half_le_log_one_add hε hε1) hη.le)
  have hbound := cavity_product_relative_error μ I R R' scale ε η (fun _ ↦ C * shellTail r)
    hscale hε hpositive (fun i _ ↦ (prefix_log_bound hpos hdecay i r).1)
    (fun i _ ↦ (prefix_log_bound hpos hdecay i r).2) hbudget
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans hbound
  filter_upwards [hpos, hempty] with x hx h0
  simp only [estimate, R, R', I, exact_product (F x) scale h0 hx]
  split
  · exact id
  · rw [sub_self, abs_zero]
    exact fun h ↦ False.elim ((not_lt_of_ge (mul_pos hε (mul_pos hscale (hx _))).le) h)

/-- Given `bias:prop:partialsix`, the row-major estimator is positive and
accurate with probability at least `1 - η`. At the first positive radius passing the
stopping test, the
logarithmic upper bound on its radius is uniform in the bias. -/
theorem logarithmic_radius_success (hpos : ∀ᵐ x ∂μ, ∀ U, 0 < F x U)
    (hempty : ∀ᵐ x ∂μ, F x ∅ = 1) (hdecay : LogDecay μ F C) (hC : 0 < C)
    (hscale : 0 < scale) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1) :
    let N := L * L
    ∃ r : ℕ, 0 < r ∧ radiusTest N C r ε η ∧
      (∀ s : ℕ, 0 < s → radiusTest N C s ε η → r ≤ s) ∧
      (r : ℝ) ≤ 1 + 2 / rate * Real.log (prefixRadiusFactor (500000 * C) rate * N / (ε * η)) ∧
      1 - η ≤ μ.real {x | 0 < estimate (F x) scale r ∧
        |estimate (F x) scale r - scale * F x Finset.univ| ≤ ε * (scale * F x Finset.univ)} := by
  intro N
  have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  classical
  have hex : ∃ s : ℕ, 0 < s ∧ radiusTest N C s ε η :=
    ⟨_, prefixRadius_pos _ _ _ _ _, radiusTest_prefixRadius hN hC hε hη⟩
  let r := Nat.find hex
  obtain ⟨hrpos, hr⟩ := Nat.find_spec hex
  have hfirst (s : ℕ) (hs : 0 < s) (htest : radiusTest N C s ε η) : r ≤ s :=
    Nat.find_min' hex ⟨hs, htest⟩
  have hbound := hfirst _ (prefixRadius_pos _ _ _ _ _) (radiusTest_prefixRadius hN hC hε hη)
  refine ⟨r, hrpos, hr, hfirst, (Nat.cast_le.mpr hbound).trans
    (prefixRadius_le_log_bound hN (by positivity) rate_pos hε hε1.le hη hη1.le), ?_⟩
  let Z (x : Ω) := scale * F x Finset.univ
  let A (x : Ω) := estimate (F x) scale r
  let good := {x | 0 < A x ∧ |A x - Z x| ≤ ε * Z x}
  let bad := {x | |A x - Z x| > ε * Z x}
  have hb : μ.real bad ≤ η :=
    failure_le_of_radiusTest hpos hempty hdecay hscale hε hε1.le hη hr
  have hcover : ∀ᵐ x ∂μ, x ∈ (Set.univ : Set Ω) → x ∈ good ∪ bad := by
    filter_upwards [hpos] with x hx _
    by_cases he : |A x - Z x| ≤ ε * Z x
    · have hz : 0 < Z x := mul_pos hscale (hx _)
      exact Or.inl ⟨by nlinarith only [(abs_le.mp he).1, mul_lt_mul_of_pos_right hε1 hz], he⟩
    · exact Or.inr (lt_of_not_ge he)
  have htotal : 1 ≤ μ.real good + μ.real bad := by
    have h : μ.real Set.univ ≤ μ.real (good ∪ bad) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hcover)
    rw [probReal_univ] at h
    exact h.trans (measureReal_union_le _ _)
  change 1 - η ≤ μ.real good
  linarith only [htotal, hb]

end PEPSProofs.BiasConstant
