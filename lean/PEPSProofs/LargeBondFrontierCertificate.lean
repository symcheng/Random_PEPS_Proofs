import PEPSProofs.UniformFrontierCertificate

/-! Uniform rational frontier certificates for `p ≥ 2`, with reference
bond dimensions six and thirteen.
The same-draw matrix and scalar deletion estimates for actual Gaussian cut
states are the analytic inputs to this certificate. -/

namespace PEPSProofs.LargeBondFrontier

open FrontierFive (Profile rootTypes fresh neighborTypes spectatorCases SqRootBound inverseSecond)
open UniformFrontier (allRows bathRows haar matrixCharge scalarCharge)

/-- The same structural recurrence can use either the uniform bond-six
certificate or the sharper certificate above bond dimension thirteen. -/
inductive Regime
  | standard
  | fast

namespace Regime

/-- The bond dimension at which the finite contact comparison is checked. -/
def base : Regime → ℕ
  | standard => 6
  | fast => 13

/-- Weight for a selected site before including its separately traced legs. -/
def siteWeight : Regime → ℕ → ℚ
  | standard, 1 => 31 / 50
  | standard, 2 => 14 / 25
  | standard, 3 => 27 / 50
  | standard, 4 => 53 / 100
  | fast, 1 => 72 / 100
  | fast, 2 => 68 / 100
  | fast, 3 => 64 / 100
  | fast, 4 => 60 / 100
  | _, _ => 1

/-- Squared error contraction at one deletion. -/
def rate : Regime → ℚ
  | standard => 19 / 20
  | fast => 21 / 25

variable (r : Regime)

theorem base_ge_six : 6 ≤ r.base := by cases r <;> decide

theorem rate_pos : 0 < r.rate := by cases r <;> norm_num [rate]

theorem rate_le_one : r.rate ≤ 1 := by cases r <;> norm_num [rate]

def weight (D s c : ℕ) : ℚ :=
  if s = 0 then 1 else r.siteWeight s * (1 / (D : ℚ)) ^ c

theorem siteWeight_pos (s : ℕ) : 0 < r.siteWeight s := by
  cases r <;> (unfold siteWeight; split <;> norm_num)

theorem siteWeight_le_one (s : ℕ) : r.siteWeight s ≤ 1 := by
  cases r <;> (unfold siteWeight; split <;> norm_num)

theorem weight_pos {D : ℕ} (hD : 0 < D) (s c : ℕ) : 0 < r.weight D s c := by
  unfold weight
  split
  · norm_num
  · have hs := r.siteWeight_pos s
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    positivity

theorem weight_le_one {D : ℕ} (hD : 0 < D) (s c : ℕ) : r.weight D s c ≤ 1 := by
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  unfold weight
  split
  · exact le_rfl
  · refine (mul_le_of_le_one_right (r.siteWeight_pos s).le ?_).trans (r.siteWeight_le_one s)
    apply pow_le_one₀ (by positivity)
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hD'

def haarCap (s : ℕ) : ℚ := 1 / (2 * r.siteWeight s)

theorem haarCap_le_rate (s : ℕ) : r.haarCap s ≤ r.rate := by
  cases r <;> (unfold haarCap rate siteWeight; split <;> norm_num at *)

def matrixCap (t : Profile) : ℚ :=
  inverseSecond (allRows r.base 2 t.1 t.2) * r.haarCap t.1

def scalarCap (t : Profile) : ℚ :=
  let k := allRows r.base 2 t.1 t.2
  inverseSecond k * (1 + 2 / k) * r.haarCap t.1 / k

/-- Product over all choices with at least one selected fresh input. -/
def nonemptyInput {α : Type*} (xs : Multiset α) (leave choose : α → ℚ) : ℚ :=
  (xs.map fun x ↦ leave x + choose x).prod - (xs.map leave).prod

def matrixOmit (D : ℕ) (t : Profile) : ℚ :=
  if t.1 = 0 then 1 / (D : ℚ) else (1 / (D : ℚ)) ^ 2

def matrixKeep (D : ℕ) (t : Profile) : ℚ :=
  if t.1 = 0 then r.weight D 1 t.2 else r.siteWeight (t.1 + 1) / r.siteWeight t.1

def matrixInput (D : ℕ) (neighbors : Multiset Profile) (other : Bool) : ℚ :=
  if (!other && (neighbors.filter fun t ↦ 0 < t.1).card == 0) then
    nonemptyInput neighbors (matrixOmit D) (r.matrixKeep D)
  else
    (neighbors.map fun t ↦ matrixOmit D t + r.matrixKeep D t).prod

def scalarInput (D : ℕ) (neighbors : Multiset Profile) : ℚ :=
  nonemptyInput neighbors (fun _ ↦ 1 / (D : ℚ)) (fun t ↦ r.weight D 1 (t.1 + t.2))

def adjacentCap (neighbors : Multiset Profile) : ℚ :=
  ((neighbors.filter fun t ↦ 0 < t.1).map fun t ↦ r.haarCap t.1).prod

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The arithmetic comparison after dividing by the parent's root weight. -/
theorem contact_certificate (root : Profile) (hr : root ∈ rootTypes) (hi : 0 < fresh root)
    (neighbors : Sym Profile (fresh root)) (hn : ∀ t ∈ neighbors, t ∈ neighborTypes root)
    (other : Bool) (ho : other ∈ spectatorCases neighbors.val) :
    SqRootBound (r.matrixCap root * r.matrixInput r.base neighbors.val other)
      (r.scalarCap root * r.scalarInput r.base neighbors.val * r.adjacentCap neighbors.val) r.rate := by
  have h : ∀ t ∈ rootTypes.filter (fun t ↦ 0 < fresh t),
      ∀ ns ∈ (neighborTypes t).sym (fresh t), ∀ b ∈ spectatorCases ns.val,
      SqRootBound (r.matrixCap t * r.matrixInput r.base ns.val b)
        (r.scalarCap t * r.scalarInput r.base ns.val * r.adjacentCap ns.val) r.rate := by
    cases r <;> decide +kernel
  exact h root (Finset.mem_filter.mpr ⟨hr, hi⟩) neighbors (Finset.mem_sym_iff.mpr hn) other ho

private theorem prod_nonneg {α : Type*} (xs : Multiset α) (f : α → ℚ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).prod := by
  apply Multiset.prod_nonneg
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact hf x hx

private theorem nonemptyInput_nonneg {α : Type*} (xs : Multiset α) (a b : α → ℚ)
    (ha : ∀ x ∈ xs, 0 ≤ a x) (hb : ∀ x ∈ xs, 0 ≤ b x) :
    0 ≤ nonemptyInput xs a b := by
  apply sub_nonneg.mpr
  exact Multiset.prod_map_le_prod_map₀ a (fun x ↦ a x + b x) ha
    (fun x hx ↦ le_add_of_nonneg_right (hb x hx))

private theorem nonemptyInput_cons {α : Type*} (xs : Multiset α) (x : α) (a b : α → ℚ) :
    nonemptyInput (x ::ₘ xs) a b =
      (a x + b x) * nonemptyInput xs a b + b x * (xs.map a).prod := by
  simp only [nonemptyInput, Multiset.map_cons, Multiset.prod_cons]
  ring

private theorem nonemptyInput_mono {α : Type*} (xs : Multiset α) (a b c d : α → ℚ)
    (ha : ∀ x ∈ xs, 0 ≤ a x) (hb : ∀ x ∈ xs, 0 ≤ b x)
    (hac : ∀ x ∈ xs, a x ≤ c x) (hbd : ∀ x ∈ xs, b x ≤ d x) :
    nonemptyInput xs a b ≤ nonemptyInput xs c d := by
  induction xs using Multiset.induction_on with
  | empty => simp [nonemptyInput]
  | cons x xs ih =>
    rw [nonemptyInput_cons, nonemptyInput_cons]
    have hx : x ∈ x ::ₘ xs := Multiset.mem_cons_self x xs
    have ha' y hy := ha y (Multiset.mem_cons_of_mem hy)
    have hb' y hy := hb y (Multiset.mem_cons_of_mem hy)
    have hac' y hy := hac y (Multiset.mem_cons_of_mem hy)
    have hbd' y hy := hbd y (Multiset.mem_cons_of_mem hy)
    exact add_le_add
      (mul_le_mul (add_le_add (hac x hx) (hbd x hx)) (ih ha' hb' hac' hbd')
        (nonemptyInput_nonneg xs a b ha' hb') (add_nonneg ((ha x hx).trans (hac x hx)) ((hb x hx).trans (hbd x hx))))
      (mul_le_mul (hbd x hx) (Multiset.prod_map_le_prod_map₀ a c ha' hac')
        (prod_nonneg xs a ha') ((hb x hx).trans (hbd x hx)))

private theorem bondInv_le {D : ℕ} (hD : r.base ≤ D) : 1 / (D : ℚ) ≤ 1 / (r.base : ℚ) := by
  have hb : 0 < r.base := by cases r <;> decide
  apply one_div_le_one_div_of_le (by exact_mod_cast hb)
  exact_mod_cast hD

private theorem matrixOmit_nonneg (D : ℕ) (t : Profile) : 0 ≤ matrixOmit D t := by
  unfold matrixOmit
  split <;> positivity

private theorem matrixKeep_nonneg {D : ℕ} (hD : 0 < D) (t : Profile) : 0 ≤ r.matrixKeep D t := by
  unfold matrixKeep
  split
  · exact (r.weight_pos hD 1 t.2).le
  · exact div_nonneg (r.siteWeight_pos _).le (r.siteWeight_pos _).le

private theorem weight_one_le {D : ℕ} (hD : r.base ≤ D) (c : ℕ) :
    r.weight D 1 c ≤ r.weight r.base 1 c := by
  simp only [weight, one_ne_zero, ite_false]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (r.bondInv_le hD) _) (r.siteWeight_pos _).le

private theorem matrixOmit_le {D : ℕ} (hD : r.base ≤ D) (t : Profile) :
    matrixOmit D t ≤ matrixOmit r.base t := by
  by_cases hs : t.1 = 0
  · simpa only [matrixOmit, hs, ite_true] using r.bondInv_le hD
  · simpa only [matrixOmit, hs, ite_false] using
      pow_le_pow_left₀ (by positivity) (r.bondInv_le hD) 2

private theorem matrixKeep_le {D : ℕ} (hD : r.base ≤ D) (t : Profile) :
    r.matrixKeep D t ≤ r.matrixKeep r.base t := by
  by_cases hs : t.1 = 0
  · simpa only [matrixKeep, hs, ite_true] using r.weight_one_le hD t.2
  · simp [matrixKeep, hs]

theorem matrixInput_le {D : ℕ} (hD : r.base ≤ D) (neighbors : Multiset Profile) (other : Bool) :
    r.matrixInput D neighbors other ≤ r.matrixInput r.base neighbors other := by
  have hpos : 0 < D := lt_of_lt_of_le (by cases r <;> decide) hD
  simp only [matrixInput]
  split
  · exact nonemptyInput_mono neighbors _ _ _ _ (fun t _ ↦ matrixOmit_nonneg D t)
      (fun t _ ↦ r.matrixKeep_nonneg hpos t) (fun t _ ↦ r.matrixOmit_le hD t)
      (fun t _ ↦ r.matrixKeep_le hD t)
  · exact Multiset.prod_map_le_prod_map₀ _ _
      (fun t _ ↦ add_nonneg (matrixOmit_nonneg D t) (r.matrixKeep_nonneg hpos t))
      (fun t _ ↦ add_le_add (r.matrixOmit_le hD t) (r.matrixKeep_le hD t))

theorem scalarInput_le {D : ℕ} (hD : r.base ≤ D) (neighbors : Multiset Profile) :
    r.scalarInput D neighbors ≤ r.scalarInput r.base neighbors := by
  have hpos : 0 < D := lt_of_lt_of_le (by cases r <;> decide) hD
  exact nonemptyInput_mono neighbors _ _ _ _ (fun _ _ ↦ by positivity)
    (fun _ _ ↦ (r.weight_pos hpos _ _).le) (fun _ _ ↦ r.bondInv_le hD)
    (fun t _ ↦ r.weight_one_le hD (t.1 + t.2))

private theorem allRows_lower {D p s c : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p) :
    allRows r.base 2 s c ≤ allRows D p s c := by
  have hD' : (r.base : ℚ) ≤ D := by exact_mod_cast hD
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold allRows bathRows
  push_cast
  gcongr

private theorem allRows_base_gt_two {s : ℕ} (hs : 0 < s) (c : ℕ) :
    2 < allRows r.base 2 s c := by
  have hb : (6 : ℚ) ≤ r.base := by exact_mod_cast r.base_ge_six
  have h₁ : (1 : ℚ) ≤ r.base := by linarith
  have hC : (1 : ℚ) ≤ (r.base : ℚ) ^ c := one_le_pow₀ h₁
  have hS : (r.base : ℚ) ≤ (r.base : ℚ) ^ s := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ hs
  unfold allRows bathRows
  push_cast
  have h : (2 * 1 * 6 : ℚ) ≤ 2 * (r.base : ℚ) ^ c * (r.base : ℚ) ^ s := by gcongr; linarith
  linarith

private theorem inverseSecond_factor {k : ℚ} (hk : 2 < k) :
    inverseSecond k = (1 + 1 / (k - 1)) * (1 + 2 / (k - 2)) := by
  unfold inverseSecond
  field_simp [show k - 1 ≠ 0 by linarith, show k - 2 ≠ 0 by linarith]
  ring

theorem inverseSecond_le {k l : ℚ} (hk : 2 < k) (hkl : k ≤ l) :
    inverseSecond l ≤ inverseSecond k := by
  rw [inverseSecond_factor hk, inverseSecond_factor (hk.trans_le hkl)]
  have h₁ := one_div_le_one_div_of_le (show 0 < k - 1 by linarith) (sub_le_sub_right hkl 1)
  have h₂ := one_div_le_one_div_of_le (show 0 < k - 2 by linarith) (sub_le_sub_right hkl 2)
  have h₃ : 0 < l - 2 := by linarith
  have h₄ : 0 < l - 1 := by linarith
  have h₅ : 0 < k - 1 := by linarith
  rw [show (2 : ℚ) / (l - 2) = 2 * (1 / (l - 2)) by ring,
    show (2 : ℚ) / (k - 2) = 2 * (1 / (k - 2)) by ring]
  gcongr

private theorem bathRows_ge_one {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (c : ℕ) :
    1 ≤ bathRows D p c := by
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  exact one_le_mul_of_one_le_of_one_le hp' (one_le_pow₀ hD')

private theorem haar_le_bathInv {D p s : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    haar D p s c ≤ 1 / bathRows D p c := by
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have ha : (1 : ℚ) ≤ bathRows D p c := bathRows_ge_one hD hp c
  have hk : (2 : ℚ) < allRows D p s c := (Regime.standard.allRows_base_gt_two hs c).trans_le (Regime.standard.allRows_lower hD hp)
  unfold haar
  apply (div_le_div_iff₀ (by nlinarith : 0 < allRows D p s c ^ 2 - 1) (by linarith)).2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let a := bathRows D p c
  let d : ℚ := D
  change a * (d ^ 2 - 1) ^ (n + 1) * a ≤ 1 * ((a * d ^ (n + 1)) ^ 2 - 1)
  have hdn : (d ^ 2 - 1) ^ n ≤ (d ^ n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by dsimp [d]; nlinarith) (by linarith) _
  have hda : (1 : ℚ) ≤ (a * d ^ n) ^ 2 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hD'))
  rw [pow_succ (d ^ 2 - 1), one_mul, pow_succ d n]
  calc
    _ ≤ a * ((d ^ n) ^ 2 * (d ^ 2 - 1)) * a := by
      have had : 0 ≤ a := by linarith
      have hd : 0 ≤ d ^ 2 - 1 := by dsimp [d]; nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn hd) had) had
    _ = (a * (d ^ n * d)) ^ 2 - (a * d ^ n) ^ 2 := by ring
    _ ≤ _ := sub_le_sub_left hda _

private theorem cap_mul_weight {D s c : ℕ} (hD : 0 < D) (hs : 0 < s) :
    r.haarCap s * r.weight D s c = 1 / (2 * (D : ℚ) ^ c) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [haarCap, weight, hs.ne', ite_false, one_div_pow]
  field_simp [hD', (r.siteWeight_pos s).ne']

private theorem bathInv_le {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (c : ℕ) :
    1 / bathRows D p c ≤ 1 / (2 * (D : ℚ) ^ c) := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right hp' (by positivity)

theorem haar_le_cap {D p s : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    haar D p s c ≤ r.haarCap s * r.weight D s c := by
  rw [r.cap_mul_weight (by omega) hs]
  exact (haar_le_bathInv hD hp hs c).trans (bathInv_le hD hp c)

theorem haar_le_rate {D p s : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    haar D p s c ≤ r.rate * r.weight D s c :=
  (r.haar_le_cap hD hp hs c).trans (mul_le_mul_of_nonneg_right (r.haarCap_le_rate s)
    (r.weight_pos (by omega) s c).le)

theorem haar_nonneg {D p s : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    0 ≤ haar D p s c := by
  have hD' : (6 : ℚ) ≤ D := by exact_mod_cast hD
  have hk : 2 < allRows D p s c := (Regime.standard.allRows_base_gt_two hs c).trans_le (Regime.standard.allRows_lower hD hp)
  unfold haar
  positivity [bathRows_ge_one hD hp c, show (0 : ℚ) ≤ (D : ℚ) ^ 2 - 1 by nlinarith,
    show (0 : ℚ) ≤ allRows D p s c ^ 2 - 1 by nlinarith]

theorem matrixCharge_le_cap {D p s : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    matrixCharge D p s c ≤ r.matrixCap (s, c) * r.weight D s c := by
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  have hD' : (6 : ℚ) ≤ D := by exact_mod_cast hD₆
  have hb : (1 : ℚ) ≤ (D : ℚ) ^ 2 := by nlinarith
  have hbath : 0 < bathRows D p c := zero_lt_one.trans_le (bathRows_ge_one hD₆ hp c)
  have hk₀ : 2 < allRows r.base 2 s c := r.allRows_base_gt_two hs c
  have hv : 0 ≤ 1 - 1 / (D : ℚ) ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hb
  have hv' : (1 - 1 / (D : ℚ) ^ 2) ^ s ≤ 1 :=
    pow_le_one₀ hv (sub_le_self _ (by positivity))
  have hinv : 0 ≤ inverseSecond (allRows r.base 2 s c) := by
    unfold inverseSecond
    positivity [show 0 < allRows r.base 2 s c - 1 by linarith,
      show 0 < allRows r.base 2 s c - 2 by linarith]
  calc
    _ ≤ inverseSecond (allRows r.base 2 s c) * 1 / bathRows D p c := by
      unfold matrixCharge
      exact div_le_div_of_nonneg_right
        (mul_le_mul (inverseSecond_le hk₀ (r.allRows_lower hD hp)) hv' (pow_nonneg hv _) hinv) hbath.le
    _ ≤ inverseSecond (allRows r.base 2 s c) * (1 / (2 * (D : ℚ) ^ c)) := by
      rw [mul_one, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (bathInv_le hD₆ hp c) hinv
    _ = _ := by rw [← r.cap_mul_weight (by omega) hs, matrixCap, mul_assoc]

theorem scalarCharge_le_cap {D p s : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    scalarCharge D p s c ≤ r.scalarCap (s, c) * r.weight D s c := by
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  let k₀ := allRows r.base 2 s c
  let k := allRows D p s c
  have hk₀ : 2 < k₀ := r.allRows_base_gt_two hs c
  have hkk : k₀ ≤ k := r.allRows_lower hD hp
  have hk : 2 < k := hk₀.trans_le hkk
  have hk₀' : 0 < k₀ := by linarith
  have hk' : 0 < k := hk₀'.trans_le hkk
  have hw := r.weight_pos (show 0 < D by omega) s c
  have hh : 0 ≤ haar D p s c := haar_nonneg hD₆ hp hs c
  have hi := inverseSecond_le hk₀ hkk
  have hb₀ : 0 ≤ inverseSecond k₀ := by
    unfold inverseSecond
    positivity [show 0 < k₀ - 1 by linarith, show 0 < k₀ - 2 by linarith]
  have ht := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 2) hk₀' hkk
  have hterm : 0 ≤ 1 + 2 / k := by positivity
  have hterm₀ : 0 ≤ 1 + 2 / k₀ := by positivity
  change inverseSecond k * (1 + 2 / k) * haar D p s c / k ≤
    inverseSecond k₀ * (1 + 2 / k₀) * r.haarCap s / k₀ * r.weight D s c
  calc
    _ ≤ (inverseSecond k₀ * (1 + 2 / k₀) * (r.haarCap s * r.weight D s c)) / k :=
      div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul hi (add_le_add_right ht 1) hterm hb₀) (r.haar_le_cap hD₆ hp hs c)
        hh (mul_nonneg hb₀ hterm₀)) hk'.le
    _ ≤ (inverseSecond k₀ * (1 + 2 / k₀) * (r.haarCap s * r.weight D s c)) / k₀ := by
      have hc : 0 < r.haarCap s := by unfold haarCap; have := r.siteWeight_pos s; positivity
      exact div_le_div_of_nonneg_left (by positivity) hk₀' hkk
    _ = _ := by ring

private theorem matrixOmit_eq {D : ℕ} (hD : 0 < D) (t : Profile) :
    matrixOmit D t = (r.weight D t.1 (t.2 + 1) / D) / r.weight D t.1 t.2 := by
  by_cases hs : t.1 = 0
  · simp [matrixOmit, weight, hs]
  · have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [matrixOmit, weight, hs, ite_false]
    rw [pow_succ (1 / (D : ℚ)) t.2, pow_two (1 / (D : ℚ))]
    field_simp [hD', (r.siteWeight_pos t.1).ne']

private theorem matrixKeep_eq {D : ℕ} (hD : 0 < D) (t : Profile) :
    r.matrixKeep D t = r.weight D (t.1 + 1) t.2 / r.weight D t.1 t.2 := by
  by_cases hs : t.1 = 0
  · simp [matrixKeep, weight, hs]
  · have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [matrixKeep, weight, hs, Nat.succ_ne_zero, ite_false]
    field_simp [hD', (r.siteWeight_pos t.1).ne']

theorem matrixInput_eq {D : ℕ} (hD : 0 < D) (neighbors : Multiset Profile) (other : Bool) :
    r.matrixInput D neighbors other =
      (neighbors.map fun t ↦ (r.weight D t.1 (t.2 + 1) / D + r.weight D (t.1 + 1) t.2) /
        r.weight D t.1 t.2).prod -
      if (!other && (neighbors.filter fun t ↦ 0 < t.1).card == 0) then 1 / (D : ℚ) ^ neighbors.card else 0 := by
  have hx (t : Profile) : matrixOmit D t + r.matrixKeep D t =
      (r.weight D t.1 (t.2 + 1) / D + r.weight D (t.1 + 1) t.2) / r.weight D t.1 t.2 := by
    rw [r.matrixOmit_eq hD, r.matrixKeep_eq hD, add_div]
  simp only [matrixInput, nonemptyInput, hx]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hm : neighbors.map (matrixOmit D) = neighbors.map (Function.const _ (1 / (D : ℚ))) := by
      refine Multiset.map_congr rfl fun t ht ↦ ?_
      have hs : t.1 = 0 := by
        by_contra! hs
        have hx : t ∈ neighbors.filter (fun u : Profile ↦ 0 < u.1) :=
          Multiset.mem_filter.mpr ⟨ht, Nat.pos_of_ne_zero hs⟩
        rw [Multiset.card_eq_zero.mp h.2] at hx
        exact (Multiset.notMem_zero _ hx).elim
      simp [matrixOmit, hs]
    rw [hm, Multiset.map_const, Multiset.prod_replicate, one_div_pow]
  · simp only [sub_zero]

theorem scalarInput_eq (D : ℕ) (neighbors : Multiset Profile) :
    r.scalarInput D neighbors = (neighbors.map fun t ↦ 1 / (D : ℚ) + r.weight D 1 (t.1 + t.2)).prod -
      1 / (D : ℚ) ^ neighbors.card := by
  unfold scalarInput nonemptyInput
  rw [show (fun _ : Profile ↦ 1 / (D : ℚ)) = Function.const _ _ by rfl,
    Multiset.map_const, Multiset.prod_replicate, one_div_pow]
  rfl

def spectatorRatio (D p : ℕ) (t : Profile) : ℚ :=
  haar D p t.1 t.2 / r.weight D t.1 t.2

theorem spectatorRatio_le_cap {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) {t : Profile}
    (hs : 0 < t.1) : r.spectatorRatio D p t ≤ r.haarCap t.1 := by
  apply (div_le_iff₀ (r.weight_pos (by omega) t.1 t.2)).2
  exact r.haar_le_cap hD hp hs t.2

private theorem spectatorRatio_nonneg {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) {t : Profile}
    (hs : 0 < t.1) : 0 ≤ r.spectatorRatio D p t :=
  div_nonneg (haar_nonneg hD hp hs t.2) (r.weight_pos (by omega) t.1 t.2).le

/-- The retained distant spectators can be dropped from the upper bound. -/
theorem spectatorRatios_le_one {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (sites : Multiset Profile)
    (hs : ∀ t ∈ sites, 0 < t.1) : (sites.map (r.spectatorRatio D p)).prod ≤ 1 := by
  have h := Multiset.prod_map_le_prod_map₀ (s := sites)
    (r.spectatorRatio D p) (Function.const _ 1)
    (fun t ht ↦ r.spectatorRatio_nonneg hD hp (hs t ht))
    (fun t ht ↦ (r.spectatorRatio_le_cap hD hp (hs t ht)).trans
      ((r.haarCap_le_rate t.1).trans r.rate_le_one))
  simpa only [Multiset.map_const, Multiset.prod_replicate, one_pow] using h

def adjacentFactor (D p : ℕ) (neighbors : Multiset Profile) : ℚ :=
  ((neighbors.filter fun t ↦ 0 < t.1).map (r.spectatorRatio D p)).prod

theorem adjacentFactor_le_cap {D p : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (neighbors : Multiset Profile) :
    r.adjacentFactor D p neighbors ≤ r.adjacentCap neighbors := by
  apply Multiset.prod_map_le_prod_map₀
  · exact fun t ht ↦ r.spectatorRatio_nonneg hD hp (Multiset.mem_filter.mp ht).2
  · exact fun t ht ↦ r.spectatorRatio_le_cap hD hp (Multiset.mem_filter.mp ht).2

private theorem matrixInput_nonneg {D : ℕ} (hD : 0 < D) (neighbors : Multiset Profile) (other : Bool) :
    0 ≤ r.matrixInput D neighbors other := by
  unfold matrixInput
  split
  · exact nonemptyInput_nonneg neighbors _ _ (fun t _ ↦ matrixOmit_nonneg D t)
      (fun t _ ↦ r.matrixKeep_nonneg hD t)
  · exact prod_nonneg neighbors _ (fun t _ ↦ add_nonneg (matrixOmit_nonneg D t) (r.matrixKeep_nonneg hD t))

private theorem scalarInput_nonneg {D : ℕ} (hD : 0 < D) (neighbors : Multiset Profile) :
    0 ≤ r.scalarInput D neighbors :=
  nonemptyInput_nonneg neighbors _ _ (fun _ _ ↦ by positivity)
    (fun t _ ↦ (r.weight_pos hD 1 (t.1 + t.2)).le)

private theorem matrixCap_nonneg {t : Profile} (ht : 0 < t.1) : 0 ≤ r.matrixCap t := by
  have hk := r.allRows_base_gt_two ht t.2
  have hs := r.siteWeight_pos t.1
  unfold matrixCap inverseSecond haarCap
  positivity [show 0 < allRows r.base 2 t.1 t.2 - 1 by linarith,
    show 0 < allRows r.base 2 t.1 t.2 - 2 by linarith]

private theorem scalarCap_nonneg {t : Profile} (ht : 0 < t.1) : 0 ≤ r.scalarCap t := by
  have hk := r.allRows_base_gt_two ht t.2
  have hs := r.siteWeight_pos t.1
  unfold scalarCap inverseSecond haarCap
  dsimp only
  positivity [show 0 < allRows r.base 2 t.1 t.2 by linarith,
    show 0 < allRows r.base 2 t.1 t.2 - 1 by linarith,
    show 0 < allRows r.base 2 t.1 t.2 - 2 by linarith]

/-- The normalized contraction inequality for actual local charge formulas. -/
theorem contact_bound {D p : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p)
    (root : Profile) (hr : root ∈ rootTypes) (hi : 0 < fresh root)
    (neighbors : Sym Profile (fresh root)) (hn : ∀ t ∈ neighbors, t ∈ neighborTypes root)
    (other : Bool) (ho : other ∈ spectatorCases neighbors.val)
    (distant : ℚ) (hdist : distant ≤ 1) :
    let w := r.weight D root.1 root.2
    let A := matrixCharge D p root.1 root.2 / w * r.matrixInput D neighbors.val other
    let B := scalarCharge D p root.1 root.2 / w * r.scalarInput D neighbors.val *
      r.adjacentFactor D p neighbors.val * distant
    (Real.sqrt (A : ℝ) + Real.sqrt (B : ℝ)) ^ 2 ≤ (r.rate : ℝ) := by
  intro w A B
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  have hD' : 0 < D := by omega
  have hs : 0 < root.1 := (Finset.mem_filter.mp hr).2.1
  have hw : 0 < w := r.weight_pos hD' root.1 root.2
  have hA : A ≤ r.matrixCap root * r.matrixInput r.base neighbors.val other :=
    mul_le_mul ((div_le_iff₀ hw).2 (r.matrixCharge_le_cap hD hp hs root.2))
      (r.matrixInput_le hD neighbors.val other) (r.matrixInput_nonneg hD' _ _) (r.matrixCap_nonneg hs)
  have hB₁ := mul_le_mul ((div_le_iff₀ hw).2 (r.scalarCharge_le_cap hD hp hs root.2))
    (r.scalarInput_le hD neighbors.val) (r.scalarInput_nonneg hD' _) (r.scalarCap_nonneg hs)
  have hadj : 0 ≤ r.adjacentFactor D p neighbors.val := by
    apply prod_nonneg
    exact fun t ht ↦ r.spectatorRatio_nonneg hD₆ hp (Multiset.mem_filter.mp ht).2
  have hB₂ := mul_le_mul hB₁ (r.adjacentFactor_le_cap hD₆ hp neighbors.val) hadj
    (mul_nonneg (r.scalarCap_nonneg hs) (r.scalarInput_nonneg (show 0 < r.base from by cases r <;> decide) _))
  have hS : 0 ≤ scalarCharge D p root.1 root.2 := by
    have hk : 2 < allRows D p root.1 root.2 := (r.allRows_base_gt_two hs root.2).trans_le (r.allRows_lower hD hp)
    unfold scalarCharge inverseSecond
    dsimp only
    positivity [haar_nonneg hD₆ hp hs root.2, show 0 < allRows D p root.1 root.2 by linarith,
      show 0 < allRows D p root.1 root.2 - 1 by linarith,
      show 0 < allRows D p root.1 root.2 - 2 by linarith]
  have hB : B ≤ r.scalarCap root * r.scalarInput r.base neighbors.val * r.adjacentCap neighbors.val :=
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (div_nonneg hS hw.le)
      (r.scalarInput_nonneg hD' _)) hadj) hdist).trans hB₂
  exact (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast hA))
    (Real.sqrt_le_sqrt (by exact_mod_cast hB))) 2).trans
      (FrontierFive.sqRootBound_real (r.contact_certificate root hr hi neighbors hn other ho))

/-- The local matrix and scalar comparison with the selected root's weight restored. -/
theorem contact_bound_weighted {D p : ℕ} (hD : r.base ≤ D) (hp : 2 ≤ p)
    (root : Profile) (hr : root ∈ rootTypes) (hi : 0 < fresh root)
    (neighbors : Sym Profile (fresh root)) (hn : ∀ t ∈ neighbors, t ∈ neighborTypes root)
    (other : Bool) (ho : other ∈ spectatorCases neighbors.val)
    (distant : ℚ) (hdist : distant ≤ 1) :
    let A := matrixCharge D p root.1 root.2 * r.matrixInput D neighbors.val other
    let B := scalarCharge D p root.1 root.2 * r.scalarInput D neighbors.val *
      r.adjacentFactor D p neighbors.val * distant
    (Real.sqrt (A : ℝ) + Real.sqrt (B : ℝ)) ^ 2 ≤ ((r.rate * r.weight D root.1 root.2 : ℚ) : ℝ) := by
  intro A B
  have hD₆ : 6 ≤ D := r.base_ge_six.trans hD
  let w := r.weight D root.1 root.2
  let An := matrixCharge D p root.1 root.2 / w * r.matrixInput D neighbors.val other
  let Bn := scalarCharge D p root.1 root.2 / w * r.scalarInput D neighbors.val *
    r.adjacentFactor D p neighbors.val * distant
  have hw : 0 < w := r.weight_pos (by omega) root.1 root.2
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw.le
  have hA : A = w * An := by
    dsimp only [A, An]
    rw [← mul_assoc, mul_comm w, div_mul_cancel₀ _ hw.ne']
  have hB : B = w * Bn := by
    dsimp only [B, Bn]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm w, div_mul_cancel₀ _ hw.ne']
  have hn := r.contact_bound hD hp root hr hi neighbors hn other ho distant hdist
  change (Real.sqrt (An : ℝ) + Real.sqrt (Bn : ℝ)) ^ 2 ≤ (r.rate : ℝ) at hn
  change (Real.sqrt (A : ℝ) + Real.sqrt (B : ℝ)) ^ 2 ≤ ((r.rate * w : ℚ) : ℝ)
  rw [hA, hB, Rat.cast_mul w An, Rat.cast_mul w Bn, Rat.cast_mul r.rate w, Real.sqrt_mul hw', Real.sqrt_mul hw',
    ← mul_add, mul_pow, Real.sq_sqrt hw', mul_comm (r.rate : ℝ)]
  exact mul_le_mul_of_nonneg_left hn hw'

end Regime

/-- Compatibility names for the bound used on the full range starting at six. -/
def rate : ℚ := 19 / 20
abbrev siteWeight := @Regime.siteWeight Regime.standard
abbrev weight := @Regime.weight Regime.standard
abbrev siteWeight_pos := @Regime.siteWeight_pos Regime.standard
abbrev siteWeight_le_one := @Regime.siteWeight_le_one Regime.standard
abbrev weight_pos := @Regime.weight_pos Regime.standard
abbrev weight_le_one := @Regime.weight_le_one Regime.standard
abbrev haarCap := @Regime.haarCap Regime.standard
theorem haarCap_le_rate (s : ℕ) : haarCap s ≤ rate := Regime.standard.haarCap_le_rate s
abbrev matrixCap := @Regime.matrixCap Regime.standard
abbrev scalarCap := @Regime.scalarCap Regime.standard
abbrev nonemptyInput := @Regime.nonemptyInput
abbrev matrixOmit := @Regime.matrixOmit
abbrev matrixKeep := @Regime.matrixKeep Regime.standard
abbrev matrixInput := @Regime.matrixInput Regime.standard
abbrev scalarInput := @Regime.scalarInput Regime.standard
abbrev adjacentCap := @Regime.adjacentCap Regime.standard
abbrev contact_certificate := @Regime.contact_certificate Regime.standard
abbrev matrixInput_le := @Regime.matrixInput_le Regime.standard
abbrev scalarInput_le := @Regime.scalarInput_le Regime.standard
abbrev inverseSecond_le := @Regime.inverseSecond_le
abbrev haar_le_cap := @Regime.haar_le_cap Regime.standard
theorem haar_le_rate {D p s : ℕ} (hD : 6 ≤ D) (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    haar D p s c ≤ rate * weight D s c :=
  Regime.standard.haar_le_rate hD hp hs c
abbrev haar_nonneg := @Regime.haar_nonneg
abbrev matrixCharge_le_cap := @Regime.matrixCharge_le_cap Regime.standard
abbrev scalarCharge_le_cap := @Regime.scalarCharge_le_cap Regime.standard
abbrev matrixInput_eq := @Regime.matrixInput_eq Regime.standard
abbrev scalarInput_eq := @Regime.scalarInput_eq Regime.standard
abbrev spectatorRatio := @Regime.spectatorRatio Regime.standard
abbrev spectatorRatios_le_one := @Regime.spectatorRatios_le_one Regime.standard
abbrev adjacentFactor := @Regime.adjacentFactor Regime.standard
abbrev adjacentFactor_le_cap := @Regime.adjacentFactor_le_cap Regime.standard
abbrev contact_bound := @Regime.contact_bound Regime.standard
abbrev contact_bound_weighted := @Regime.contact_bound_weighted Regime.standard

end PEPSProofs.LargeBondFrontier
