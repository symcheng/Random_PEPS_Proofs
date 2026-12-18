import PEPSProofs.CheckerboardStarTariffs

/-! The positive inverse-moment envelope and exact centered prices
of the bond-six checkerboard singleton comparison. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

/-- Bound a geometric inverse by its linear term and the endpoint
quadratic remainder. -/
theorem reciprocal_quadratic_le {a x : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hx₁ : x ≤ 1) :
    (1 - a * x)⁻¹ ≤ 1 + a * x + (a ^ 2 / (1 - a)) * x ^ 2 := by
  have hd : 0 < 1 - a := sub_pos.mpr ha₁
  have hDen : 1 - a ≤ 1 - a * x := by
    exact sub_le_sub_left (mul_le_of_le_one_right ha hx₁) 1
  have hd' := hd.trans_le hDen
  have he : (1 - a * x)⁻¹ = 1 + a * x + (a ^ 2 / (1 - a * x)) * x ^ 2 := by
    field_simp [hd'.ne']
    ring
  rw [he]
  gcongr

private theorem quadratic_mul_le {a b c d x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    (1 + a * x + b * x ^ 2) * (1 + c * x + d * x ^ 2) ≤
      1 + (a + c) * x + ((1 + a + b) * (1 + c + d) - 1 - (a + c)) * x ^ 2 := by
  have hx₂ : x ^ 2 ≤ 1 := pow_le_one₀ hx hx₁
  have h₁ : (a * d + b * c) * x ≤ a * d + b * c := mul_le_of_le_one_right (by positivity) hx₁
  have h₂ : b * d * x ^ 2 ≤ b * d := mul_le_of_le_one_right (by positivity) hx₂
  calc
    _ = 1 + (a + c) * x + ((b + d + a * c) + (a * d + b * c) * x + b * d * x ^ 2) * x ^ 2 := by
      ring
    _ ≤ 1 + (a + c) * x + ((b + d + a * c) + (a * d + b * c) + b * d) * x ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl h₁) h₂) (sq_nonneg x))
    _ = _ := by ring

/-- Multiplying the geometric inverses preserves an upper quadratic
envelope. Its remainder matches the endpoint (x=1) exactly. -/
theorem reciprocalProduct_quadratic_le (weights : List ℝ)
    (h : ∀ a ∈ weights, 0 ≤ a ∧ a < 1) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    let L := weights.sum
    let R := (weights.map fun a ↦ (1 - a)⁻¹).prod - 1 - L
    0 ≤ R ∧ (weights.map fun a ↦ (1 - a * x)⁻¹).prod ≤ 1 + L * x + R * x ^ 2 := by
  induction weights with
  | nil => simp
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hAs (b : ℝ) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
    let L := as.sum
    let R := (as.map fun b ↦ (1 - b)⁻¹).prod - 1 - L
    let u := a ^ 2 / (1 - a)
    obtain ⟨hR, hBound⟩ := ih hAs
    have hL : 0 ≤ L := List.sum_nonneg fun b hb ↦ (hAs b hb).1
    have hu : 0 ≤ u := div_nonneg (sq_nonneg a) (sub_nonneg.mpr ha.2.le)
    have he : (1 - a)⁻¹ = 1 + a + u := by
      dsimp only [u]
      field_simp [(sub_pos.mpr ha.2).ne']
      ring
    have hAtOne : (as.map fun b ↦ (1 - b)⁻¹).prod = 1 + L + R := by
      dsimp only [R]
      ring
    have hTail : 0 ≤ (as.map fun b ↦ (1 - b * x)⁻¹).prod := by
      refine List.prod_nonneg fun y hy ↦ ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact inv_nonneg.mpr (sub_nonneg.mpr ((mul_le_of_le_one_right (hAs b hb).1 hx₁).trans (hAs b hb).2.le))
    simp only [List.sum_cons, List.map_cons, List.prod_cons, he, hAtOne]
    change 0 ≤ (1 + a + u) * (1 + L + R) - 1 - (a + L) ∧ _
    constructor
    · rw [show (1 + a + u) * (1 + L + R) - 1 - (a + L) =
          u + R + a * L + a * R + u * L + u * R by ring]
      have h₁ : 0 ≤ u + R + a * L := add_nonneg (add_nonneg hu hR) (mul_nonneg ha.1 hL)
      exact add_nonneg (add_nonneg (add_nonneg h₁ (mul_nonneg ha.1 hR)) (mul_nonneg hu hL))
        (mul_nonneg hu hR)
    · have hUp : 0 ≤ 1 + a * x + u * x ^ 2 :=
        add_nonneg (add_nonneg zero_le_one (mul_nonneg ha.1 hx)) (mul_nonneg hu (sq_nonneg x))
      exact (mul_le_mul (reciprocal_quadratic_le ha.1 ha.2 hx₁) hBound hTail hUp).trans
        (quadratic_mul_le ha.1 hu hL hR hx hx₁)

def inverseMomentEndpoint (n k : ℕ) : ℚ :=
  ((List.range n).map fun j ↦ 1 - ((j + 1 : ℕ) : ℚ) / k).prod⁻¹

def inverseMomentLinear (n k : ℕ) : ℚ := (n : ℚ) * (n + 1) / (2 * k)

def inverseMomentRemainder (n k : ℕ) : ℚ :=
  inverseMomentEndpoint n k - 1 - inverseMomentLinear n k

def unconditionedPrice (k rows : ℕ) : ℚ :=
  (1 + 2 / (k : ℚ)) * ((rows : ℚ) / (rows - 2 : ℕ)) *
    (1 + 1 / (2 * (rows - 3) : ℕ))

private def blackCurvatureTerms (k : ℕ) : List (ℚ × ℕ × ℕ × ℕ) :=
  let r₀ : ℚ := 1 - 1 / (k : ℚ) ^ 2
  let r₁ : ℚ := 1 + 2 / (k : ℚ)
  let r₂ : ℚ := r₁ / (k : ℚ) ^ 2
  [(r₀, 0, 0, 1), (2 * r₀ / k, 0, 1, 3), (r₀ / 2, 1, 1, 3),
    (r₂, 0, 2, 5), ((r₁ - r₀) / 2, 1, 2, 5)]

def blackCurvaturePrice (k rows : ℕ) (first second : ℚ) : ℚ :=
  let moment : ℕ → ℚ := fun d ↦ if d = 0 then 1 else if d = 1 then first else second
  let component : ℚ × ℕ × ℕ × ℕ → ℚ := fun (coefficient, a, p, power) ↦
    ((List.range (power + 1)).map fun j ↦
      let n := a + j
      coefficient * (Nat.choose power j : ℚ) * (n.factorial : ℚ) / ((rows : ℚ) ^ n) *
        (moment (p + j) + inverseMomentLinear (n + 1) rows * moment (p + j + 1) +
          inverseMomentRemainder (n + 1) rows * moment (p + j + 2))).sum
  ((blackCurvatureTerms k).map component).sum

/-- Exact finite evaluations used by the two centered singleton tariffs. -/
theorem singletonCurvature_prices :
    haar false 1 0 * unconditionedPrice 12 12 = 931 / 1287 ∧
    blackCurvaturePrice 6 12 (276 / 1000) (113 / 1000) = 5025311 / 4320000 ∧
    blackCurvaturePrice 6 12 (276 / 1000) (113 / 1000) < signedPrice true 1 0 := by
  decide +kernel

/-- The ten non-detached, non-singleton ordinary estimates fit the
spectator-free tariffs consumed by the star certificate. -/
theorem unconditionedPrice_le_signedPrice :
    ∀ (black : Bool) (i c : Fin 4),
      1 < i.val + 1 + c.val → i.val + 1 + c.val < 4 →
      haar black (i.val + 1) c.val *
        unconditionedPrice (rows black (i.val + 1) c.val) (rows false (i.val + 1) c.val) ≤
        signedPrice black (i.val + 1) c.val := by
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardStar
