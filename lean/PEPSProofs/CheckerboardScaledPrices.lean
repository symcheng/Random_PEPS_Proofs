import PEPSProofs.CheckerboardScaleValues
import PEPSProofs.CheckerboardCurvatureCertificate

/-! Finite-dimensional estimates for fd:eq:checker6AB and fd:eq:checker6emptysite.
The half cross coefficient below must fit both the star and the white-arm prices.
The comparison is for the minimum row counts 1 or 3, with 3 physical rows. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open CheckerboardStar (rootUpper inverseSecond matrixPrice scalarPrice signedPrice
  crossPrice unconditionedPrice rows)

def localRows (D : ℕ) (b : Bool) (o t : ℕ) := minRows b * D ^ (o + t)

def localHaar (D : ℕ) (b : Bool) (o t : ℕ) : ℚ :=
  ((minRows b * D ^ t * (D ^ 2 - 1) ^ o : ℕ) : ℚ) / (localRows D b o t ^ 2 - 1 : ℕ)

def matrix (D : ℕ) (b : Bool) (o t : ℕ) : ℚ :=
  let k := localRows D b o t
  let k₀ := localRows D false o t
  localHaar D b o t * (1 - 1 / (k : ℚ) ^ 2) * rootUpper (inverseSecond k * inverseSecond k₀)

def scalar (D : ℕ) (b : Bool) (o t : ℕ) : ℚ :=
  let k := localRows D b o t
  let k₀ := localRows D false o t
  localHaar D b o t / (k : ℚ) *
    rootUpper (inverseSecond k * inverseSecond k₀ * (1 + 2 / (k : ℚ)) * (1 + 2 / (k₀ : ℚ)))

def signed (D : ℕ) (b : Bool) (o t : ℕ) : ℚ :=
  if o = 1 ∧ t = 0 then
    localHaar D b o t * unconditionedPrice (localRows D b o t) (localRows D false o t)
  else matrix D b o t + scalar D b o t + 2 * rootUpper (matrix D b o t * scalar D b o t)

def halfCross (b : Bool) (o t : ℕ) : ℚ :=
  min (42 / 100) (373 / (100 * (rows b o t : ℚ))) * matrixPrice b o t

abbrev fits (D : ℕ) (b : Bool) (o t : ℕ) : Prop :=
  let r := ratio b o t (4 - (o + t))
  let X := r * matrix D b o t
  let Y := r * discount D o t * scalar D b o t
  let U := matrixPrice b o t
  let V := scalarPrice b o t
  let C := halfCross b o t
  r * signed D b o t ≤ signedPrice b o t ∧
    0 ≤ X ∧ X ≤ U ∧ 0 ≤ Y ∧ Y ≤ V ∧
    0 ≤ C ∧ C ^ 2 ≤ U * V ∧ 2 * C ≤ crossPrice b o t ∧
    C ≤ 373 / (100 * (rows b o t : ℚ)) * U ∧
    (max 0 (rootUpper (X * Y) - C)) ^ 2 ≤ (U - X) * (V - Y)

/-- Compare a covariance with the regular cross price. The two unused
diagonal terms cover the excess over twice the half cross coefficient. -/
theorem slack {X Y U V C : ℚ} {a b M S Z : ℝ}
    (hx : X ≤ U) (hy : Y ≤ V)
    (hg : (max 0 (rootUpper (X * Y) - C)) ^ 2 ≤ (U - X) * (V - Y))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ M) (hs : 0 ≤ S)
    (hM : M ≤ (X : ℝ) * a) (hS : S ≤ (Y : ℝ) * b) (hz : Z ^ 2 ≤ M * S) :
    M - 2 * Z + S ≤ (U : ℝ) * a + (V : ℝ) * b + 2 * (C : ℝ) * Real.sqrt (a * b) := by
  let R := (rootUpper (X * Y) : ℝ)
  have hr : 0 ≤ R := by
    unfold R
    exact_mod_cast CheckerboardStar.rootUpper_nonneg (X * Y)
  have hxy : (X : ℝ) * (Y : ℝ) ≤ R ^ 2 := by
    unfold R
    exact_mod_cast CheckerboardStar.le_rootUpper_sq (X * Y)
  have hab := mul_nonneg ha hb
  have hz' : -Z ≤ R * Real.sqrt (a * b) := by
    apply le_of_sq_le_sq _ (mul_nonneg hr (Real.sqrt_nonneg _))
    rw [neg_sq, mul_pow, Real.sq_sqrt hab]
    refine hz.trans ((mul_le_mul hM hS hs (hm.trans hM)).trans ?_)
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right hxy hab
  let u := (U : ℝ) - X
  let v := (V : ℝ) - Y
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hx)
  have hv : 0 ≤ v := sub_nonneg.mpr (by exact_mod_cast hy)
  have hh : (max 0 (R - (C : ℝ))) ^ 2 ≤ u * v := by
    unfold u v R
    exact_mod_cast hg
  have hc := mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (Real.le_sqrt_of_sq_le hh)) (Real.sqrt_nonneg (a * b))
  rw [← Real.sqrt_mul (mul_nonneg hu hv), mul_mul_mul_comm u v,
    Real.sqrt_mul (mul_nonneg hu ha)] at hc
  have h := two_mul_le_add_sq (Real.sqrt (u * a)) (Real.sqrt (v * b))
  rw [Real.sq_sqrt (mul_nonneg hu ha), Real.sq_sqrt (mul_nonneg hv hb)] at h
  unfold u v at h hc
  linarith only [hM, hS, hz', h, hc]

theorem row_comparison {D o t : ℕ} {b : Bool} (hf : fits D b o t)
    {a z M S Z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hm : 0 ≤ M) (hs : 0 ≤ S)
    (hc : Z ^ 2 ≤ M * S)
    (hM : M ≤ ((ratio b o t (4 - (o + t)) * matrix D b o t : ℚ) : ℝ) * a)
    (hS : S ≤ ((ratio b o t (4 - (o + t)) * discount D o t * scalar D b o t : ℚ) : ℝ) * z) :
    let A := (matrixPrice b o t : ℝ)
    let B := (scalarPrice b o t : ℝ)
    let L := M - 2 * Z + S
    L ≤ A * a + B * z + (crossPrice b o t : ℝ) * Real.sqrt (a * z) ∧
      L ≤ (Real.sqrt (A * a) + Real.sqrt (B * z)) ^ 2 ∧
      L ≤ A * a + B * z +
        2 * min (Real.sqrt (A * B)) (373 / (100 * (rows b o t : ℝ)) * A) * Real.sqrt (a * z) := by
  intro A B L
  obtain ⟨_, hx, hu, hy, hv, _, hsq, hcross, hcap, hg⟩ := hf
  have h := slack hu hv hg ha hz hm hs hM hS hc
  have hA : 0 ≤ A := by unfold A; exact_mod_cast hx.trans hu
  have hB : 0 ≤ B := by unfold B; exact_mod_cast hy.trans hv
  let C := (halfCross b o t : ℝ)
  have h₁ : 2 * C ≤ (crossPrice b o t : ℝ) := by unfold C; exact_mod_cast hcross
  have h₂ : C ≤ Real.sqrt (A * B) := by
    apply Real.le_sqrt_of_sq_le
    unfold A B C
    exact_mod_cast hsq
  have h₃ : C ≤ 373 / (100 * (rows b o t : ℝ)) * A := by
    unfold C A
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_mul] using
      (Rat.cast_le (K := ℝ)).mpr hcap
  have hroot := Real.sqrt_nonneg (a * z)
  refine ⟨h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hroot)), ?_,
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_min h₂ h₃) (by norm_num)) hroot))⟩
  rw [add_sq, Real.sq_sqrt (mul_nonneg hA ha), Real.sq_sqrt (mul_nonneg hB hz), mul_assoc,
    ← Real.sqrt_mul (mul_nonneg hA ha), mul_mul_mul_comm A a, Real.sqrt_mul (mul_nonneg hA hB)]
  have he := mul_le_mul_of_nonneg_right h₂ hroot
  change L ≤ A * a + B * z + 2 * C * Real.sqrt (a * z) at h
  linarith only [he, h]

/-- With no spectators the two inputs coincide. For a singleton the
curvature estimate is supplied separately. All other rows use Cauchy. -/
theorem signed_comparison {D o t : ℕ} {b : Bool} (hf : fits D b o t)
    {a M S Z : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M) (hs : 0 ≤ S)
    (hc : Z ^ 2 ≤ M * S)
    (hM : M ≤ (matrix D b o t : ℝ) * a) (hS : S ≤ (scalar D b o t : ℝ) * a)
    (h₁ : o = 1 → t = 0 → M - 2 * Z + S ≤ (localHaar D b o t : ℝ) *
      (unconditionedPrice (localRows D b o t) (localRows D false o t) : ℝ) * a)
    (hr : 0 ≤ (ratio b o t (4 - (o + t)) : ℝ)) :
    (ratio b o t (4 - (o + t)) : ℝ) * (M - 2 * Z + S) ≤ (signedPrice b o t : ℝ) * a := by
  have h : M - 2 * Z + S ≤ (signed D b o t : ℝ) * a := by
    rw [signed]
    split
    · rename_i h
      rw [Rat.cast_mul]
      exact h₁ h.1 h.2
    have hr₀ : 0 ≤ (rootUpper (matrix D b o t * scalar D b o t) : ℝ) := by
      exact_mod_cast CheckerboardStar.rootUpper_nonneg _
    have hs₀ : (matrix D b o t : ℝ) * (scalar D b o t : ℝ) ≤
        (rootUpper (matrix D b o t * scalar D b o t) : ℝ) ^ 2 := by
      exact_mod_cast CheckerboardStar.le_rootUpper_sq _
    have hz : -Z ≤ (rootUpper (matrix D b o t * scalar D b o t) : ℝ) * a := by
      apply le_of_sq_le_sq _ (mul_nonneg hr₀ ha)
      rw [neg_sq, mul_pow]
      refine hc.trans ((mul_le_mul hM hS hs (hm.trans hM)).trans ?_)
      rw [mul_mul_mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_right hs₀ (sq_nonneg _)
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    linarith only [hM, hS, hz]
  refine (mul_le_mul_of_nonneg_left h hr).trans ?_
  rw [← mul_assoc, ← Rat.cast_mul]
  exact mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr hf.1) ha

set_option maxHeartbeats 2400000 in
/-- All six dimensions, both colours and the six non-detached profiles.
The signed branch does not use a spectator discount. -/
theorem finite_prices {D o t : ℕ} (hD : 7 ≤ D) (hD' : D ≤ 12)
    (b : Bool) (ho : 0 < o) (hf : o + t < 4) : fits D b o t := by
  suffices ht : ∀ (d : Fin 6) (c : Bool) (i j : Fin 3),
      i.val + 1 + j.val < 4 → fits (d.val + 7) c (i.val + 1) j.val by
    have h := ht ⟨D - 7, by omega⟩ b ⟨o - 1, by omega⟩ ⟨t, by omega⟩ (by dsimp; omega)
    simpa only [Nat.sub_add_cancel hD, Nat.sub_add_cancel ho] using h
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardScale
