import PEPSProofs.ReadoutWickEight
import PEPSProofs.ReadoutWickRootSpins

/-! Physical weights in the eight-copy comparison with traced readouts. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Each physical label is chosen once per cycle. With trace weights this gives
an exact factor of one half per transposition. -/
theorem wickPhysicalFactor_traced (π : Equiv.Perm J) :
    wickPhysicalFactor (fun _ ↦ 1 / 2) π = (1 / 2 : ℝ) ^ wickSpinLength π := by
  classical
  let c := π.cycleType.card + (Fintype.card J - π.support.card)
  let u : ℝ := (1 / 2 : ℝ) ^ Fintype.card J
  let p (f : J → Fin 2) := ∀ j, f (π j) = f j
  have hu : u = (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ wickSpinLength π := by
    rw [← pow_add]
    exact congrArg ((1 / 2 : ℝ) ^ ·) (wickSpinLength_add_orbitCount π).symm
  calc
    _ = ∑ f : J → Fin 2, (if p f then 1 else 0) * u := by
      unfold wickPhysicalFactor wickMixedPhysicalFactor
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [p, u, Finset.prod_const, Finset.card_univ, ite_mul, one_mul, zero_mul]
    _ = (2 : ℝ) ^ c * u := by
      rw [← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype, wickInvariantFunction_card, Nat.cast_pow]
      rfl
    _ = _ := by
      rw [hu, ← mul_assoc, ← mul_pow]
      norm_num

/-- A pointwise bound on each readout row compares the entire Wick coefficient
to the traced coefficient. The exponent counts only the active copies. -/
theorem wickMixedPhysicalFactor_le_traced {c : ℝ} {w : J → Fin 2 → ℝ}
    (h₀ : ∀ j s, 0 ≤ w j s) (h : ∀ j s, w j s ≤ c / 2) (π : Equiv.Perm J) :
    wickMixedPhysicalFactor w π ≤ c ^ Fintype.card J * (1 / 2 : ℝ) ^ wickSpinLength π := by
  classical
  let p (f : J → Fin 2) := ∀ j, f (π j) = f j
  calc
    _ ≤ ∑ f : J → Fin 2, if p f then ∏ _j : J, c / 2 else 0 := by
      unfold wickMixedPhysicalFactor
      refine Finset.sum_le_sum fun f _ ↦ ?_
      change (if p f then ∏ j, w j (f j) else 0) ≤ if p f then ∏ _j : J, c / 2 else 0
      by_cases hf : p f
      · simp only [hf, ite_true]
        exact Finset.prod_le_prod₀ (fun j _ ↦ h₀ j (f j)) (fun j _ ↦ h j (f j))
      · simp only [hf, ite_false, le_rfl]
    _ = c ^ Fintype.card J * wickPhysicalFactor (fun _ ↦ 1 / 2) π := by
      unfold wickPhysicalFactor wickMixedPhysicalFactor
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [p, Finset.prod_const, Finset.card_univ, mul_ite, mul_zero]
      split_ifs <;> simp [div_eq_mul_inv, mul_pow]
    _ = _ := by rw [wickPhysicalFactor_traced]

/-- Extending a permutation by fixed labels leaves its transposition length unchanged. -/
theorem wickSpinLength_ofSubtype {p : J → Prop} [DecidablePred p] [Fintype (Subtype p)]
    (π : Equiv.Perm (Subtype p)) : wickSpinLength (Equiv.Perm.ofSubtype π) = wickSpinLength π := by
  simp only [wickSpinLength, Equiv.Perm.cycleType_ofSubtype]
  congr 1
  rw [Equiv.Perm.support_ofSubtype, Finset.card_map]
  apply congrArg Finset.card
  ext i
  simp only [Equiv.Perm.mem_support]

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
private theorem wickJoinWeights_at_const {p t : ℕ} {w : V → Fin p → Fin 2 → ℝ}
    {w' : V → Fin t → Fin 2 → ℝ} {x : V} {c : Fin 2 → ℝ}
    (hw : w x = fun _ ↦ c) (hw' : w' x = fun _ ↦ c) : wickJoinWeights w w' x = fun _ ↦ c := by
  funext j
  refine @Fin.addCases p t (fun j ↦ wickJoinWeights w w' x j = c) ?_ ?_ j
  · intro i
    simp only [wickJoinWeights, Fin.append_left, hw]
  · intro i
    simp only [wickJoinWeights, Fin.append_right, hw']

private theorem wickEightWeights_nonroot (q : ℝ) (h : V → Option (Fin 2)) {r x : V}
    (hx : x ≠ r) (a k : Fin 2) :
    wickEightWeights (wickRootWeights q h r a k) x = fun _ ↦ effectWeight q h x := by
  have hw : wickRootWeights q h r a k x = fun _ ↦ effectWeight q h x := by
    funext j
    simp [wickRootWeights, hx]
  have hj := wickJoinWeights_at_const hw hw
  exact wickJoinWeights_at_const hj hj

omit [LinearOrder V] in
private theorem effectWeight_le_one_sub {q : ℝ} (hq : q ≤ 1 / 2) (h : V → Option (Fin 2))
    (x : V) (s : Fin 2) : effectWeight q h x s ≤ 1 - q := by
  cases hx : h x with
  | none => simp [effectWeight, hx]; linarith
  | some a =>
      by_cases hs : a = s
      · simp [effectWeight, hx, flipWeight, hs]
      · simp [effectWeight, hx, flipWeight, hs]
        linarith

/-- On a nonroot site the noisy physical coefficients cost at most
`(1 + α)^8` relative to the traced coefficient, where `α = 1 - 2q`. -/
theorem wickEightRootCoefficient_le_traced {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (h : V → Option (Fin 2)) {r x : V} (hx : x ≠ r) (a k : Fin 2)
    (T : Finset (Fin 8)) (π : Equiv.Perm T) :
    (wickReplicaCoefficient (wickEightWeights (wickRootWeights q h r a k) x) T π).re ≤
      (1 + (1 - 2 * q)) ^ 8 * (1 / 2 : ℝ) ^ wickSpinLength (Equiv.Perm.ofSubtype π) := by
  rw [wickEightWeights_nonroot q h hx a k, wickSpinLength_ofSubtype]
  have hα : 1 ≤ 1 + (1 - 2 * q) := by linarith
  unfold wickReplicaCoefficient
  split_ifs
  · rw [Complex.ofReal_re]
    have hw (j : T) (s : Fin 2) : effectWeight q h x s ≤ (1 + (1 - 2 * q)) / 2 :=
      (effectWeight_le_one_sub hq₁ h x s).trans_eq (by ring)
    refine (wickMixedPhysicalFactor_le_traced
      (fun (_ : T) s ↦ effectWeight_nonneg hq (by linarith) h x s) hw π).trans ?_
    have hcard : Fintype.card T ≤ 8 := by simpa using (Finset.card_le_univ T)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα hcard) (by positivity)
  · simp only [Complex.zero_re]
    have hα' : 0 ≤ 1 + (1 - 2 * q) := zero_le_one.trans hα
    positivity

omit [LinearOrder V] in
private theorem wickJoinMasks_card {p t : ℕ} (m : V → Finset (Fin p)) (m' : V → Finset (Fin t))
    (x : V) : (wickJoinMasks m m' x).card = (m x).card + (m' x).card := by
  let b (j : Fin (p + t)) := Fin.append (fun k ↦ decide (k ∈ m x)) (fun k ↦ decide (k ∈ m' x)) j
  have eq_sum : (wickJoinMasks m m' x).card = ∑ j : Fin (p + t), if b j = true then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  have hm : Finset.univ.filter (fun j ↦ j ∈ m x) = m x := by ext; simp
  have hm' : Finset.univ.filter (fun j ↦ j ∈ m' x) = m' x := by ext; simp
  rw [eq_sum, Fin.sum_univ_add]
  simp only [b, Fin.append_left, Fin.append_right, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id, hm, hm']

omit [LinearOrder V] in
/-- When each of the four pairs contributes an active copy, every surviving
eight-copy permutation has at least two transpositions. -/
theorem wickEightMasks_two_le_length (m₀ m₁ m₂ m₃ : V → Finset (Fin 2)) (x : V)
    (h₀ : (m₀ x).Nonempty) (h₁ : (m₁ x).Nonempty) (h₂ : (m₂ x).Nonempty) (h₃ : (m₃ x).Nonempty)
    (π : Equiv.Perm (wickEightMasks m₀ m₁ m₂ m₃ x)) (hp : π.support = Finset.univ) :
    2 ≤ wickSpinLength (Equiv.Perm.ofSubtype π) := by
  rw [wickSpinLength_ofSubtype]
  have hc := twice_wickCycleCount_le_support π
  have hn : 4 ≤ π.support.card := by
    rw [hp, Finset.card_univ, Fintype.card_coe, wickEightMasks, wickJoinMasks_card,
      wickJoinMasks_card, wickJoinMasks_card]
    have h₀' := Finset.card_pos.mpr h₀
    have h₁' := Finset.card_pos.mpr h₁
    have h₂' := Finset.card_pos.mpr h₂
    have h₃' := Finset.card_pos.mpr h₃
    omega
  unfold wickSpinLength
  omega

omit [LinearOrder V] in
private theorem wickJoinWeights_nonneg_of_nonneg {p t : ℕ} {w : V → Fin p → Fin 2 → ℝ}
    {w' : V → Fin t → Fin 2 → ℝ} (hw : ∀ v j s, 0 ≤ w v j s) (hw' : ∀ v j s, 0 ≤ w' v j s) :
    ∀ v j s, 0 ≤ wickJoinWeights w w' v j s := by
  intro v j s
  refine @Fin.addCases p t (fun j ↦ 0 ≤ wickJoinWeights w w' v j s) ?_ ?_ j
  · intro i
    simpa only [wickJoinWeights, Fin.append_left] using hw v i s
  · intro i
    simpa only [wickJoinWeights, Fin.append_right] using hw' v i s

variable [Fintype V]

/-- Extract the physical tilt once per nonroot site. The root remains bounded
by one because each of its effects has total weight one. -/
theorem wickEightRootCoefficient_prod_le_traced {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (h : V → Option (Fin 2)) (S : Finset V) (r : V) (hr : r ∈ S) (a k : Fin 2)
    (M : V → Finset (Fin 8)) (π : (x : V) → Equiv.Perm (M x)) :
    (∏ x, (wickReplicaCoefficient (wickEightWeights (wickRootWeights q h r a k) x) (M x) (π x)).re) ≤
      ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1) *
        ∏ x ∈ S.erase r, (1 / 2 : ℝ) ^ wickSpinLength (Equiv.Perm.ofSubtype (π x)) := by
  classical
  let w := wickRootWeights q h r a k
  let f (x : V) := (wickReplicaCoefficient (wickEightWeights w x) (M x) (π x)).re
  let g (x : V) := (1 / 2 : ℝ) ^ wickSpinLength (Equiv.Perm.ofSubtype (π x))
  let b : ℝ := (1 + (1 - 2 * q)) ^ (8 : ℕ)
  have hW (x : V) (j s : Fin 2) : 0 ≤ w x j s := wickRootWeights_nonneg hq (by linarith) h r x a k j s
  have hJ := wickJoinWeights_nonneg_of_nonneg hW hW
  have hEight : ∀ x j s, 0 ≤ wickEightWeights w x j s := wickJoinWeights_nonneg_of_nonneg hJ hJ
  have hsum : ∀ x j, ∑ s, wickEightWeights w x j s = 1 :=
    sum_wickEightWeights w (fun x j ↦ sum_wickRootWeights q h r x a k j)
  have h0 (x : V) : 0 ≤ f x := by
    unfold f wickReplicaCoefficient
    split_ifs
    · rw [Complex.ofReal_re]
      exact wickMixedPhysicalFactor_nonneg (fun (j : M x) s ↦ hEight x j.val s) (π x)
    · simp
  have h1 (x : V) : f x ≤ 1 := by
    unfold f wickReplicaCoefficient
    split_ifs
    · rw [Complex.ofReal_re]
      exact wickMixedPhysicalFactor_le_one (fun (j : M x) s ↦ hEight x j.val s)
        (fun (j : M x) ↦ hsum x j.val) (π x)
    · simp
  have hfilter : (Finset.univ : Finset V).filter (fun x ↦ x ∈ S.erase r) = S.erase r := by ext; simp
  calc
    _ = ∏ x, f x := rfl
    _ ≤ ∏ x, if x ∈ S.erase r then b * g x else 1 := by
      refine Finset.prod_le_prod₀ (fun x _ ↦ h0 x) fun x _ ↦ ?_
      by_cases hx : x ∈ S.erase r
      · rw [ite_eq_left hx]
        exact wickEightRootCoefficient_le_traced hq hq₁ h (Finset.mem_erase.mp hx).1 a k (M x) (π x)
      · rw [ite_eq_right hx]
        exact h1 x
    _ = _ := by
      rw [← Finset.prod_filter, hfilter, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hr]

end PEPSProofs.ReadoutBorn
