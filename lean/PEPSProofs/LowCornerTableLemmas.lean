import PEPSProofs.LowCornerTableTypes
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-! Coverage of the finite tests and side conditions of the certificate. -/

namespace PEPSProofs.LowCorner

open UniformFrontier (haar)
open FrontierFive (rootTypes)

variable {D p t : ℕ}

theorem mem_bags {m : Grades} {n b : ℕ} (hn : m.card = n) (hb : ∀ z ∈ m, z ≤ b) :
    m ∈ bags n b := by
  induction n generalizing m b with
  | zero =>
    rw [Multiset.card_eq_zero.mp hn]
    simp [bags]
  | succ n ih =>
    have hne : m ≠ 0 := by intro h; simp [h] at hn
    obtain ⟨z, hz, hmax⟩ := Multiset.exists_max_image id hne
    obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem hz
    subst m
    rw [Multiset.card_cons] at hn
    exact List.mem_flatMap.mpr ⟨z, List.mem_range.mpr (Nat.lt_succ_of_le (hb z hz)),
      List.mem_map.mpr ⟨q, ih (Nat.succ.inj hn)
        (fun y hy ↦ hmax y (Multiset.mem_cons_of_mem hy)), rfl⟩⟩

theorem mem_shorter {m : Grades} {n b : ℕ} (hn : m.card < n) (hb : ∀ z ∈ m, z ≤ b) :
    m ∈ shorter n b := by
  exact List.mem_flatMap.mpr ⟨m.card, List.mem_range.mpr hn, mem_bags rfl hb⟩

theorem tilt_ge_one (D z : ℕ) : 1 ≤ tilt D z := by
  unfold tilt
  split <;> rcases z with _ | _ | _ | _ | _ | z <;>
    first | decide +kernel | change (1 : ℚ) ≤ 1000 / 1000; norm_num

theorem tilt_anti (dims : Pair D p) {u : ℕ} (hu : u ≤ t) (ht : t ≤ 4) :
    tilt D t ≤ tilt D u := by
  have h : ∀ t ∈ Finset.range 5, ∀ z ∈ Finset.range (t+1), tilt D t ≤ tilt D z := by
    rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  exact h _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr (by omega))

theorem largeWeight_one_le (D : ℕ) (m : Grades) : 1 ≤ largeWeight D m := by
  exact Multiset.one_le_prod_map fun z _ ↦ tilt_ge_one D z

theorem factor_nonneg (D : ℕ) (m : Grades) : 0 ≤ factor D m := by
  by_cases h : m.card ≤ (if D = 3 then 3 else 0)
  · rw [factor, ite_eq_left h]
    positivity
  · rw [factor, ite_eq_right h]
    exact zero_le_one.trans (largeWeight_one_le D m)

set_option maxHeartbeats 4000000 in
theorem factor_facts (dims : Pair D p) (m : Grades) (hm : ∀ z ∈ m, z ≤ 4) :
    factor D m ≤ largeWeight D m ∧ (0 < m.card → 3 / 10 ≤ factor D m) ∧
    factor D (1 ::ₘ m) ≤ factor D (0 ::ₘ m) ∧ factor D m ≤ rate * factor D (4 ::ₘ m) := by
  by_cases hs : m.card < 4
  · have h : (shorter 4 4).all (fun m ↦ decide (factor D m ≤ largeWeight D m ∧
        (0 < m.card → 3 / 10 ≤ factor D m) ∧ factor D (1 ::ₘ m) ≤ factor D (0 ::ₘ m) ∧
        factor D m ≤ rate * factor D (4 ::ₘ m))) = true := by
      rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h _ (mem_shorter hs hm))
  have hk : (if D = 3 then 3 else 0) < m.card := by split <;> omega
  have hx (z : ℕ) : factor D (z ::ₘ m) = tilt D z * largeWeight D m := by
    simp only [factor, Multiset.card_cons, ite_eq_right (show ¬ m.card + 1 ≤ (if D = 3 then 3 else 0) by
      omega), largeWeight, Multiset.map_cons, Multiset.prod_cons]
  rw [hx, hx, hx, show factor D m = largeWeight D m from ite_eq_right (not_le.mpr hk)]
  have h1 := largeWeight_one_le D m
  have h0 := zero_le_one.trans h1
  have hr : 1 ≤ rate * tilt D 4 := by
    rcases dims with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  rw [← mul_assoc]
  exact ⟨le_rfl, fun _ ↦ (by norm_num : (3 : ℚ) / 10 ≤ 1).trans h1,
    mul_le_mul_of_nonneg_right (tilt_anti dims (by decide : 0 ≤ 1) (by decide)) h0,
    le_mul_of_one_le_left h0 hr⟩

set_option maxHeartbeats 3000000 in
theorem haar_facts (dims : Pair D p) {o c : ℕ} (hs : 0 < o) (ht : o + c = cutCount t)
    (h4 : t ≤ 4) :
    0 < haar D p o c ∧ haar D p o c * tilt D t ≤ 1 ∧
    (o + c < 4 → haar D p o c * haarStep D p (o+c) false = haar D p o (c+1) ∧
      haar D p o c * haarStep D p (o+c) true = haar D p (o+1) c) := by
  have h : ∀ t ∈ Finset.range 5, ∀ oc ∈ rootTypes, oc.1 + oc.2 = cutCount t →
      0 < haar D p oc.1 oc.2 ∧ haar D p oc.1 oc.2 * tilt D t ≤ 1 ∧
      (oc.1 + oc.2 < 4 → haar D p oc.1 oc.2 * haarStep D p (oc.1+oc.2) false =
        haar D p oc.1 (oc.2+1) ∧ haar D p oc.1 oc.2 * haarStep D p (oc.1+oc.2) true =
        haar D p (oc.1+1) oc.2) := by
    rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  apply h t (Finset.mem_range.mpr (by omega)) (o,c) _ ht
  unfold cutCount at ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
    Finset.mem_range.mpr ?_⟩, hs, ?_⟩ <;> dsimp <;> omega

theorem coeff_nonneg (dims : Pair D p) (ht : t ≤ 4) :
    0 ≤ matrixCoeff (rows D p t) ∧ 0 ≤ scalarCoeff (rows D p t) ∧
    0 ≤ mixedCoeff (rows D p t) ∧
    ∀ j ∈ Finset.range 5, 0 ≤ mass D p (cutCount t) j := by
  have h : ∀ t ∈ Finset.range 5, 0 ≤ matrixCoeff (rows D p t) ∧ 0 ≤ scalarCoeff (rows D p t) ∧
      0 ≤ mixedCoeff (rows D p t) ∧ ∀ j ∈ Finset.range 5, 0 ≤ mass D p (cutCount t) j := by
    rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  exact h _ (Finset.mem_range.mpr (by omega))

/-- The finite checks suffice for every number of remote endpoints. In
the tail the common multiplier `s` is the product of all remote tilts.
The scalar term divides by a fixed lower bound for this product. -/
theorem envelope (dims : Pair D p) {a b : Grades}
    (ha : a.card = 4 - cutCount t) (hz : ∀ z ∈ a, z ≤ legLimit t) (hf : fits t a)
    (ht : t ≤ 3) (hb : ∀ z ∈ b, z ≤ t) (checked : checkGrade D p t = true) :
    ∃ (tail : Bool) (seen : Grades) (s : ℚ), contactCheck D p t tail a seen ∧
      0 < lower D t tail a ∧ lower D t tail a ≤ s ∧
      s * cap D tail seen (t ::ₘ oldGrades a) = factor D ((t ::ₘ oldGrades a) + b) ∧
      ∀ m : Grades, (∀ z ∈ m, z ≤ 4) → factor D (m + b) ≤ s * cap D tail seen m := by
  have h := List.all_eq_true.mp checked a (mem_bags ha hz)
  rw [checkAt, ite_eq_left hf, Bool.and_eq_true] at h
  by_cases hsmall : b.card < quota D a
  · have hc := of_decide_eq_true (List.all_eq_true.mp h.2 _ (mem_shorter hsmall hb))
    refine ⟨false, b, 1, hc, ?_, ?_, ?_, ?_⟩ <;> simp [lower, cap]
  have h1 := tilt_ge_one D t
  have hprod : tilt D t ^ b.card ≤ largeWeight D b := by
    have h0 := zero_le_one.trans h1
    have hle := Multiset.prod_map_le_prod_map₀ (s := b) (fun _ ↦ tilt D t) (tilt D)
      (fun _ _ ↦ h0) (fun z hzb ↦ tilt_anti dims (hb z hzb) (by omega))
    rwa [Multiset.map_const', Multiset.prod_replicate] at hle
  refine ⟨true, 0, largeWeight D b, of_decide_eq_true h.1,
    pow_pos (zero_lt_one.trans_le h1) _, (pow_le_pow_right₀ h1 (le_of_not_gt hsmall)).trans hprod,
    ?_, ?_⟩
  · have hl : ¬ ((t ::ₘ oldGrades a) + b).card ≤ (if D = 3 then 3 else 0) := by
      rw [Multiset.card_add, Multiset.card_cons]
      unfold quota at hsmall
      omega
    rw [factor, ite_eq_right hl, cap, ite_eq_left rfl, largeWeight, largeWeight, largeWeight,
      Multiset.map_add, Multiset.prod_add, mul_comm]
  · intro m hm
    have h4 : ∀ z ∈ m + b, z ≤ 4 := by
      intro z hzm
      rcases Multiset.mem_add.mp hzm with hzm | hzb
      · exact hm z hzm
      · exact (hb z hzb).trans (by omega)
    refine (factor_facts dims _ h4).1.trans_eq ?_
    simp only [cap, ite_true, largeWeight, Multiset.map_add, Multiset.prod_add, mul_comm]

end PEPSProofs.LowCorner
