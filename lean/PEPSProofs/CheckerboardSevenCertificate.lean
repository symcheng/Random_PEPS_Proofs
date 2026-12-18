import PEPSProofs.DenseBathRateCertificate
import Mathlib.Tactic

/-! The rational routing checks for the local mixed-cavity charge at
bond dimension seven. The scalar inverse-moment endpoints are explicit
inputs to the analytic application of the certificate. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- Single black, single white, or a black-white dimer, with the earlier
neighbor counts offset by two at singletons and one at dimer endpoints. -/
abbrev CheckerboardSevenBlock := Fin 3 ⊕ (Fin 3 ⊕ (Fin 3 × Fin 3))

/-- The count of later white vertices offering a gift at each of the four
possible recipient multiplicities. At most two offers fit in a legal block. -/
abbrev CheckerboardSevenOffers := Fin 4 → Fin 3

namespace CheckerboardSevenBlock

def blackCount : CheckerboardSevenBlock → ℕ
  | .inr (.inl _) => 0
  | _ => 1

def whiteCount : CheckerboardSevenBlock → ℕ
  | .inl _ => 0
  | _ => 1

def internalEdge : CheckerboardSevenBlock → ℕ
  | .inr (.inr _) => 1
  | _ => 0

def firstEarlier : CheckerboardSevenBlock → ℕ
  | .inl i => i.val + 2
  | .inr (.inl i) => i.val + 2
  | .inr (.inr (i, _)) => i.val + 1

def whiteEarlier : CheckerboardSevenBlock → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i.val + 2
  | .inr (.inr (_, j)) => j.val + 1

def earlierEdges (b : CheckerboardSevenBlock) : ℕ :=
  b.firstEarlier + b.internalEdge + b.internalEdge * b.whiteEarlier

def rows (b : CheckerboardSevenBlock) : ℕ :=
  (if b.blackCount = 0 then 2 else 1) * 7 ^ b.firstEarlier

def columns (b : CheckerboardSevenBlock) : ℕ :=
  b.internalEdge * (2 * 7 ^ b.whiteEarlier)

def capacity (b : CheckerboardSevenBlock) : ℕ :=
  b.blackCount * (4 - b.firstEarlier - b.internalEdge)

def offerTotal (o : CheckerboardSevenOffers) : ℕ := ∑ j, (o j).val

def legal (b : CheckerboardSevenBlock) (o : CheckerboardSevenOffers) : Prop :=
  offerTotal o ≤ b.capacity

instance (b : CheckerboardSevenBlock) (o : CheckerboardSevenOffers) : Decidable (b.legal o) :=
  inferInstanceAs (Decidable (offerTotal o ≤ b.capacity))

def blackDegreeAtLeast (b : CheckerboardSevenBlock) (o : CheckerboardSevenOffers) (d : ℕ) : ℕ :=
  if d ≤ b.firstEarlier + b.internalEdge + offerTotal o then b.blackCount else 0

def sourceOffers (b : CheckerboardSevenBlock) (j : Fin 4) : ℕ :=
  if b.whiteEarlier = j.val + 1 then j.val + 1 else 0

end CheckerboardSevenBlock

private def offerCoefficient : Fin 4 → ℚ :=
  ![-265692, -107332, -38148, 0]

private def offerFractions (o : CheckerboardSevenOffers) : List ℚ :=
  ((List.ofFn fun j : Fin 4 ↦ List.replicate (o j).val ((j.val + 1 : ℕ) : ℚ)⁻¹).flatten).reverse

private def giftCoefficient : List ℚ → ℕ → ℚ
  | [], h => if h = 0 then 1 else 0
  | a :: rest, h =>
      (1 - a) * giftCoefficient rest h +
        match h with
        | 0 => 0
        | s + 1 => a * giftCoefficient rest s

/-- The independent uniform recipient choices, evaluated by the same
Bernoulli convolution as the routing verifier. -/
def checkerboardSevenRoutingProbability (o : CheckerboardSevenOffers) (h : ℕ) : ℚ :=
  giftCoefficient (offerFractions o) h

-- Rows from checkerboard_shifted_angles.py, using the centers from
-- checkerboard_seven_routing_check.py. Each pair stores the rounded endpoint
-- (denominator 10^7) and an upper log price numerator (denominator 10^8).
-- The keys are the row count, dimer column count, and incoming gift count.
private def routingInputs : ℕ × ℕ × ℕ → ℕ × ℕ
  | (7, 14, 0) => (12222355, 15051118)
  | (7, 14, 1) => (11498646, 10473316)
  | (7, 14, 2) => (11092500, 7776310)
  | (7, 98, 0) => (11229705, 8698307)
  | (7, 98, 1) => (10743216, 5376706)
  | (7, 98, 2) => (10467089, 3423816)
  | (7, 686, 0) => (11095883, 7799180)
  | (7, 686, 1) => (10640258, 4654474)
  | (7, 686, 2) => (10381312, 2806665)
  | (49, 0, 0) => (11073758, 7649482)
  | (49, 0, 1) => (10623204, 4534169)
  | (49, 0, 2) => (10367092, 2703861)
  | (49, 14, 0) => (10742641, 5372692)
  | (49, 14, 1) => (10651700, 4735082)
  | (49, 98, 0) => (10226820, 1682146)
  | (49, 98, 1) => (10164311, 1222319)
  | (49, 686, 0) => (10155782, 1159359)
  | (49, 686, 1) => (10097146, 725080)
  | (98, 0, 0) => (10517261, 3782455)
  | (343, 0, 0) => (10144003, 1072322)
  | (343, 0, 1) => (10086009, 642311)
  | (343, 14, 0) => (10549118, 4009289)
  | (343, 98, 0) => (10093608, 698796)
  | (343, 686, 0) => (10030808, 230706)
  | (686, 0, 0) => (10071634, 535341)
  | (2401, 0, 0) => (10020393, 152793)
  | (4802, 0, 0) => (10010190, 76388)
  | _ => (10000000, 0)

def checkerboardSevenInverseEndpoint (b : CheckerboardSevenBlock) (h : ℕ) : ℚ :=
  ((routingInputs (b.rows, b.columns, h)).1 : ℚ) / 10 ^ 7

def checkerboardSevenLogEndpoint (b : CheckerboardSevenBlock) (h : ℕ) : ℚ :=
  ((routingInputs (b.rows, b.columns, h)).2 : ℚ) / 10 ^ 8

/-- The five cavity charges before including the cancelling offer prices. -/
def checkerboardSevenRoutingCharge (b : CheckerboardSevenBlock) (o : CheckerboardSevenOffers) : ℚ :=
  (1153850 * (b.blackCount : ℚ) + 319560 * (b.whiteCount : ℚ) - 77970 * (b.earlierEdges : ℚ) -
    114444 * (b.blackDegreeAtLeast o 3 : ℚ) - 81650 * (b.blackDegreeAtLeast o 4 : ℚ)) / 10 ^ 7

private def offerCharge (b : CheckerboardSevenBlock) (o : CheckerboardSevenOffers) : ℚ :=
  (∑ j : Fin 4, offerCoefficient j * ((o j).val - (b.sourceOffers j : ℚ))) / 10 ^ 7

private def expPartial (t : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 7, t ^ j / (j.factorial : ℚ)

private theorem expPartial_le_exp {t : ℚ} (ht : 0 ≤ t) :
    (expPartial t : ℝ) ≤ Real.exp (t : ℝ) := by
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast ht
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  push_cast [expPartial]
  exact (Real.summable_pow_div_factorial _).sum_le_tsum _ fun j _ ↦ by positivity

/-- There are exactly 87 legal block/offer pairs. -/
theorem checkerboardSevenRouting_count :
    (Finset.univ.filter (fun z : CheckerboardSevenBlock × CheckerboardSevenOffers ↦
      z.1.legal z.2)).card = 87 := by
  decide +kernel

private theorem routingEndpoint_valid :
    ∀ (b : CheckerboardSevenBlock) (h : Fin 3),
      h.val ≤ b.capacity →
        checkerboardSevenInverseEndpoint b h ≤ expPartial (4 / 3 * checkerboardSevenLogEndpoint b h) := by
  decide +kernel

/-- These are all 87 exact linear inequalities, together with the
normalization and the support of their recipient distributions. -/
theorem checkerboardSevenRouting_rational_certificate :
    ∀ (b : CheckerboardSevenBlock) (o : CheckerboardSevenOffers), b.legal o →
      (∀ h : Fin 3, 0 ≤ checkerboardSevenRoutingProbability o h) ∧
      (∀ h : Fin 3, CheckerboardSevenBlock.offerTotal o < h.val → checkerboardSevenRoutingProbability o h = 0) ∧
      (∑ h : Fin 3, checkerboardSevenRoutingProbability o h) = 1 ∧
      (∑ h : Fin 3, checkerboardSevenRoutingProbability o h * checkerboardSevenLogEndpoint b h) ≤
        checkerboardSevenRoutingCharge b o + offerCharge b o := by
  decide +kernel

/-- The rational endpoint really encloses the scaled natural logarithm
through the positive exponential series. -/
theorem checkerboardSevenLogEndpoint_bounds (b : CheckerboardSevenBlock) (h : Fin 3)
    (hcap : h.val ≤ b.capacity) {x : ℝ} (hx : 0 < x) (hInv : x ≤ checkerboardSevenInverseEndpoint b h) :
    (3 / 4 : ℝ) * Real.log x ≤ checkerboardSevenLogEndpoint b h := by
  have hNonneg : 0 ≤ checkerboardSevenLogEndpoint b h := by
    unfold checkerboardSevenLogEndpoint
    positivity
  have ht : (0 : ℚ) ≤ 4 / 3 * checkerboardSevenLogEndpoint b h := by positivity
  have hr : (checkerboardSevenInverseEndpoint b h : ℝ) ≤ expPartial (4 / 3 * checkerboardSevenLogEndpoint b h) := by
    exact_mod_cast routingEndpoint_valid b h hcap
  have hlog := (Real.log_le_iff_le_exp hx).2 (hInv.trans (hr.trans (expPartial_le_exp ht)))
  push_cast at hlog
  linarith only [hlog]

/-- Turn the exact routing inequality into the local weighted log charge,
assuming the indicated scalar Gaussian inverse-moment endpoints. -/
theorem checkerboardSevenRouting_logCharge (b : CheckerboardSevenBlock)
    (o : CheckerboardSevenOffers) (hLegal : b.legal o)
    (x : Fin 3 → ℝ) (hx : ∀ h, 0 < x h)
    (hInv : ∀ h : Fin 3, h.val ≤ CheckerboardSevenBlock.offerTotal o →
      x h ≤ checkerboardSevenInverseEndpoint b h) :
    (∑ h : Fin 3, (checkerboardSevenRoutingProbability o h : ℝ) * (3 / 4 * Real.log (x h))) ≤
      (checkerboardSevenRoutingCharge b o + offerCharge b o : ℚ) := by
  obtain ⟨hPos, hZero, _, hCertificate⟩ := checkerboardSevenRouting_rational_certificate b o hLegal
  calc
    _ ≤ ∑ h : Fin 3, (checkerboardSevenRoutingProbability o h : ℝ) *
        (checkerboardSevenLogEndpoint b h : ℝ) := by
      refine Finset.sum_le_sum fun h _ ↦ ?_
      by_cases hh : h.val ≤ CheckerboardSevenBlock.offerTotal o
      · exact mul_le_mul_of_nonneg_left
          (checkerboardSevenLogEndpoint_bounds b h (hh.trans hLegal) (hx h) (hInv h hh))
          (by exact_mod_cast hPos h)
      · simp only [hZero h (lt_of_not_ge hh), Rat.cast_zero, zero_mul, le_rfl]
    _ ≤ _ := by exact_mod_cast hCertificate

/-- Count the offers of a given multiplicity by their recipients or by
their white sources. No relation between distinct recipient charges is used. -/
theorem checkerboardSevenRouting_offer_incidence {B W : Type*} [Fintype B] [Fintype W]
    [DecidableEq B] (neighbors : W → Finset B) (j : ℕ) :
    (∑ b : B, (Finset.univ.filter fun w : W ↦ b ∈ neighbors w ∧ (neighbors w).card = j).card) =
      ∑ w : W, if (neighbors w).card = j then j else 0 := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : (neighbors w).card = j
  · have hSet : Finset.univ.filter (fun b : B ↦ b ∈ neighbors w) = neighbors w := by
      ext b
      simp
    simp only [hw, and_true, ite_true, ← Finset.card_filter, hSet]
  · simp [hw]

private theorem checkerboardSevenRouting_offer_sum {J : Type*} [Fintype J]
    (b : J → CheckerboardSevenBlock) (o : J → CheckerboardSevenOffers)
    (hBalance : ∀ j : Fin 4, ∑ v, (o v j).val = ∑ v, (b v).sourceOffers j) :
    ∑ v, offerCharge (b v) (o v) = 0 := by
  unfold offerCharge
  rw [← Finset.sum_div, Finset.sum_comm]
  have h (j : Fin 4) : ∑ v, (offerCoefficient j) *
      (((o v j).val : ℚ) - ((b v).sourceOffers j : ℚ)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      hBalance j, sub_self, mul_zero]
  simp only [h, Finset.sum_const_zero, zero_div]

/-- Balance the auxiliary charges over the support and keep the selected-face
edge and degree lower bounds. Each cavity can use its own block order. -/
theorem checkerboardSevenRouting_support_charge {J : Type*} [Fintype J]
    (b : J → CheckerboardSevenBlock) (o : J → CheckerboardSevenOffers)
    (hLegal : ∀ v, (b v).legal (o v))
    (x : J → Fin 3 → ℝ) (hx : ∀ v h, 0 < x v h)
    (hInv : ∀ v (h : Fin 3), h.val ≤ CheckerboardSevenBlock.offerTotal (o v) →
      x v h ≤ checkerboardSevenInverseEndpoint (b v) h)
    (hBalance : ∀ j : Fin 4, ∑ v, (o v j).val = ∑ v, (b v).sourceOffers j)
    {e n₃ n₄ : ℕ} (he : e ≤ ∑ v, (b v).earlierEdges)
    (h₃ : n₃ ≤ ∑ v, (b v).blackDegreeAtLeast (o v) 3)
    (h₄ : n₄ ≤ ∑ v, (b v).blackDegreeAtLeast (o v) 4) :
    let B := ∑ v, (b v).blackCount
    let W := ∑ v, (b v).whiteCount
    (∑ v, ∑ h : Fin 3, (checkerboardSevenRoutingProbability (o v) h : ℝ) *
        (3 / 4 * Real.log (x v h))) ≤
      (1153850 * (B : ℝ) + 319560 * (W : ℝ) - 77970 * (e : ℝ) -
        114444 * (n₃ : ℝ) - 81650 * (n₄ : ℝ)) / 10 ^ 7 := by
  intro B W
  have hAux : (∑ v, (offerCharge (b v) (o v) : ℝ)) = 0 := by
    exact_mod_cast checkerboardSevenRouting_offer_sum b o hBalance
  have hLocal (v : J) := checkerboardSevenRouting_logCharge (b v) (o v) (hLegal v) (x v)
    (hx v) (hInv v)
  have hSum : (∑ v, ∑ h : Fin 3, (checkerboardSevenRoutingProbability (o v) h : ℝ) *
        (3 / 4 * Real.log (x v h))) ≤ ∑ v, (checkerboardSevenRoutingCharge (b v) (o v) : ℝ) := by
    calc
      _ ≤ ∑ v, ((checkerboardSevenRoutingCharge (b v) (o v) + offerCharge (b v) (o v) : ℚ) : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ hLocal v
      _ = _ := by simp only [Rat.cast_add, Finset.sum_add_distrib, hAux, add_zero]
  refine hSum.trans ?_
  simp only [checkerboardSevenRoutingCharge, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast]
  rw [← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  have heR : (e : ℝ) ≤ ↑(∑ v, (b v).earlierEdges) := by exact_mod_cast he
  have h₃R : (n₃ : ℝ) ≤ ↑(∑ v, (b v).blackDegreeAtLeast (o v) 3) := by exact_mod_cast h₃
  have h₄R : (n₄ : ℝ) ≤ ↑(∑ v, (b v).blackDegreeAtLeast (o v) 4) := by exact_mod_cast h₄
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change 1153850 * (B : ℝ) + 319560 * (W : ℝ) - 77970 * ↑(∑ v, (b v).earlierEdges) -
    114444 * ↑(∑ v, (b v).blackDegreeAtLeast (o v) 3) - 81650 * ↑(∑ v, (b v).blackDegreeAtLeast (o v) 4) ≤ _
  linarith only [heR, h₃R, h₄R]

end PEPSProofs.ReadoutBorn
