import PEPSProofs.CheckerboardScaledPrices
import PEPSProofs.LargeBondFrontierCertificate

/-! Monotonicity of the Born coefficients in fd:eq:checker6AB and
fd:eq:checker6emptysite. A measured root retains one physical row,
while an unmeasured root retains p. Both use p rows in the reference trace. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open CheckerboardStar (inverseSecond unconditionedPrice rootUpper)

variable {D o t k l K L : ℕ}

theorem inverse_le (hk : 3 < k) (hK : k ≤ K) : inverseSecond K ≤ inverseSecond k := by
  have he (j : ℕ) (hj : 3 < j) : inverseSecond j = FrontierFive.inverseSecond (j : ℚ) := by
    simp only [inverseSecond, FrontierFive.inverseSecond, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 2 ≤ j),
      Nat.cast_one, Nat.cast_ofNat]
  rw [he k hk, he K (hk.trans_le hK)]
  exact LargeBondFrontier.inverseSecond_le (by exact_mod_cast (show 2 < k by omega))
    (by exact_mod_cast hK)

theorem curvature_le (hk : 3 < k) (hl : 3 < l) (hK : k ≤ K) (hL : l ≤ L) :
    unconditionedPrice K L ≤ unconditionedPrice k l := by
  have hr (j : ℕ) (hj : 3 < j) : (j : ℚ) / (j - 2 : ℕ) = 1 + 2 / (j - 2 : ℕ) := by
    have h : (2 : ℚ) < j := by exact_mod_cast (show 2 < j by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ j), Nat.cast_ofNat]
    field_simp
    ring
  have h : 0 < 2 * (l - 3) := by omega
  have h₀ : 0 < l - 2 := by omega
  rw [unconditionedPrice, unconditionedPrice, hr l hl, hr L (hl.trans_le hL)]
  gcongr

theorem root_le {x y : ℚ} (h : x ≤ y) : Real.sqrt (x : ℝ) ≤ (rootUpper y : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · exact_mod_cast CheckerboardStar.rootUpper_nonneg y
  exact_mod_cast h.trans (CheckerboardStar.le_rootUpper_sq y)

theorem row_lower (hD : 7 ≤ D) (ho : 0 < o) (b : Bool) (t : ℕ) :
    3 < localRows D b o t := by
  have hs : D ≤ D ^ (o + t) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ D) (show 1 ≤ o + t by omega)
  exact (show 3 < D ^ (o + t) by omega).trans_le
    (Nat.le_mul_of_pos_left _ (by cases b <;> decide : 0 < minRows b))

/-- Write the Haar price using the total row count k = a D^o. -/
def rowFactor (D o k : ℕ) : ℚ :=
  (((D ^ 2 - 1 : ℕ) : ℚ) ^ o / (D : ℚ) ^ o) * k / ((k : ℚ) ^ 2 - 1)

theorem rowFactor_eq (hD : 7 ≤ D) (ho : 0 < o) (b : Bool) (t : ℕ) :
    rowFactor D o (localRows D b o t) = localHaar D b o t := by
  have hk := row_lower hD ho b t
  have hl : 1 ≤ localRows D b o t ^ 2 := Nat.one_le_pow 2 _ (by omega)
  unfold localHaar rowFactor
  rw [Nat.cast_sub hl, Nat.cast_pow, Nat.cast_one]
  congr 1
  rw [localRows, pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  field_simp

theorem factor_nonneg (D o : ℕ) (hk : 3 < k) : 0 ≤ rowFactor D o k := by
  have h : (3 : ℚ) < k := by exact_mod_cast hk
  exact div_nonneg (by positivity) (by nlinarith)

theorem factor_decreases (D o : ℕ) (hk : 3 < k) (hK : k ≤ K) :
    rowFactor D o K ≤ rowFactor D o k := by
  have h : (3 : ℚ) < k := by exact_mod_cast hk
  have hh : (k : ℚ) ≤ K := by exact_mod_cast hK
  have hh' := h.trans_le hh
  rw [rowFactor, rowFactor, mul_div_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hh)
    (by positivity : (0 : ℚ) ≤ (k : ℚ) * K + 1)]

theorem matrix_decreases (D o : ℕ) (hk : 3 < k) (hK : k ≤ K) :
    rowFactor D o K * (1 - 1 / (K : ℚ) ^ 2) ≤ rowFactor D o k * (1 - 1 / (k : ℚ) ^ 2) := by
  have h (j : ℕ) (hj : 3 < j) : rowFactor D o j * (1 - 1 / (j : ℚ) ^ 2) =
      (((D ^ 2 - 1 : ℕ) : ℚ) ^ o / (D : ℚ) ^ o) / j := by
    have hp : (3 : ℚ) < j := by exact_mod_cast hj
    have hn : (j : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
    rw [rowFactor]
    field_simp
  rw [h k hk, h K (hk.trans_le hK)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hK)

def bornMatrix (D o k l : ℕ) : ℝ :=
  ((rowFactor D o k * (1 - 1 / (k : ℚ) ^ 2) : ℚ) : ℝ) *
    Real.sqrt ((inverseSecond k * inverseSecond l : ℚ) : ℝ)

def bornScalar (D o k l : ℕ) : ℝ :=
  ((rowFactor D o k / k : ℚ) : ℝ) * Real.sqrt
    ((inverseSecond k * inverseSecond l * (1 + 2 / (k : ℚ)) * (1 + 2 / (l : ℚ)) : ℚ) : ℝ)

/-- The two ordinary Born coefficients and the singleton curvature bound
decrease when either of the two row counts increases. -/
theorem prices_le (hD : 7 ≤ D) (ho : 0 < o) (b : Bool)
    (hK : localRows D b o t ≤ K) (hL : localRows D false o t ≤ L) :
    bornMatrix D o K L ≤ (matrix D b o t : ℝ) ∧
    bornScalar D o K L ≤ (scalar D b o t : ℝ) ∧
    rowFactor D o K * unconditionedPrice K L ≤
      localHaar D b o t * unconditionedPrice (localRows D b o t) (localRows D false o t) := by
  have hk := row_lower hD ho b t
  have hl := row_lower hD ho false t
  have h₁ := inverse_le hk hK
  have h₂ := inverse_le hl hL
  have h₃ := mul_le_mul h₁ h₂ (by unfold inverseSecond; positivity)
    (by unfold inverseSecond; positivity)
  have hf := factor_decreases D o hk hK
  have hn := factor_nonneg D o hk
  have hp : (0 : ℚ) ≤ 1 - 1 / (localRows D b o t : ℚ) ^ 2 := by
    have h : (3 : ℚ) < localRows D b o t := by exact_mod_cast hk
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1)
      (by nlinarith)).trans (by norm_num))
  rw [bornMatrix, matrix, bornScalar, scalar, ← rowFactor_eq hD ho,
    Rat.cast_mul (rowFactor _ _ _ * _), Rat.cast_mul (rowFactor _ _ _ / _)]
  refine ⟨mul_le_mul ((Rat.cast_le (K := ℝ)).mpr (matrix_decreases D o hk hK))
    (root_le h₃) (Real.sqrt_nonneg _)
    (by exact_mod_cast mul_nonneg hn hp), ?_, ?_⟩
  · have he (m M : ℕ) (hm : 3 < m) (hle : m ≤ M) :
        (1 + 2 / (M : ℚ)) ≤ 1 + 2 / (m : ℚ) := by gcongr
    have ha := he _ _ hk hK
    have hb := he _ _ hl hL
    refine mul_le_mul ((Rat.cast_le (K := ℝ)).mpr ?_) (root_le ?_) (Real.sqrt_nonneg _)
      (by exact_mod_cast div_nonneg hn (Nat.cast_nonneg (localRows D b o t) : (0 : ℚ) ≤ _))
    · exact div_le_div₀ hn hf (by positivity) (by exact_mod_cast hK)
    exact mul_le_mul (mul_le_mul h₃ ha (by positivity) (by unfold inverseSecond; positivity))
      hb (by positivity) (by unfold inverseSecond; positivity)
  exact mul_le_mul hf (curvature_le hk hl hK hL) (by unfold unconditionedPrice; positivity) hn

/-- The physical count is reduced only at a measured black site. The
reference trace still uses every physical row. -/
theorem born_prices {p : ℕ} (hD : 7 ≤ D) (hp : 3 ≤ p) (ho : 0 < o) (t : ℕ)
    (b m : Bool) (hm : m = true → b = true) :
    let k := (if m then 1 else p) * D ^ (o + t)
    let k₀ := p * D ^ (o + t)
    bornMatrix D o k k₀ ≤ (matrix D b o t : ℝ) ∧
    bornScalar D o k k₀ ≤ (scalar D b o t : ℝ) ∧
    rowFactor D o k * unconditionedPrice k k₀ ≤
      localHaar D b o t * unconditionedPrice (localRows D b o t) (localRows D false o t) := by
  have h : minRows b ≤ if m then 1 else p := by
    cases m <;> cases b <;> simp_all [minRows]
    omega
  exact prices_le hD ho b (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ hp)

end PEPSProofs.ReadoutBorn.CheckerboardScale
