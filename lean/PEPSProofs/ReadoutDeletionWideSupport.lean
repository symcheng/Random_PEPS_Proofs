import PEPSProofs.ReadoutDeletionTorusCharge

/-! The simplified large-bond support estimate with the same size
and edge weights as the audited contour tail. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The spin contribution before adding the two deletion charges. -/
def wideSharpSpinWeight (d q : ℝ) (L n b : ℕ) : ℝ :=
  Real.sqrt 96 * (Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2))) ^ n *
    spinCharge d ^ ((n : ℝ) / L) * ((Real.sqrt d)⁻¹ * spinCharge d ^ (1 / 4 : ℝ)) ^ b

/-- The seam weight incurred by the spin and deletion orders. -/
def readoutWideSeamCharge (d : ℝ) : ℝ := spinCharge d * cavityCharge d ^ (10 : ℕ)

def readoutWideSizeCharge (d q : ℝ) : ℝ :=
  Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2)) * cavityCharge (d ^ 2)

theorem deletion_spinCharge_one_le {d : ℝ} (hd : 0 ≤ d) : 1 ≤ spinCharge d := by
  unfold spinCharge
  linarith [show 0 ≤ 6 / d by positivity, show 0 ≤ 10 / d ^ 2 by positivity,
    show 0 ≤ 4 / d ^ 3 by positivity]

theorem readoutWideSeamCharge_one_le {d : ℝ} (hd : 4 < d) : 1 ≤ readoutWideSeamCharge d := by
  exact one_le_mul_of_one_le_of_one_le (deletion_spinCharge_one_le (by linarith))
    (one_le_pow₀ (one_le_cavityCharge_of_large hd))

theorem wideSharpSpinWeight_nonneg {d q : ℝ} (hd : 0 ≤ d) (L n b : ℕ) :
    0 ≤ wideSharpSpinWeight d q L n b := by
  unfold wideSharpSpinWeight
  positivity [zero_le_one.trans (deletion_spinCharge_one_le hd)]

/-- Square of the weight in which the rooted four-copy sum is naturally
bounded. -/
theorem wideSharpSpinWeight_sq {d q : ℝ} (hd : 0 < d) (L n b : ℕ) :
    wideSharpSpinWeight d q L n b ^ 2 =
      96 * purity q ^ n * spinCharge (d ^ 2) ^ n *
        spinCharge d ^ ((b : ℝ) / 2 + 2 * (n : ℝ) / L) * d⁻¹ ^ b := by
  have hK := zero_le_one.trans (deletion_spinCharge_one_le hd.le)
  have hK2 := zero_le_one.trans (deletion_spinCharge_one_le (sq_nonneg d))
  have hp : 0 ≤ purity q := by unfold purity; positivity
  have hHalf : (spinCharge d ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = spinCharge d ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    norm_num
  have hSeam : (spinCharge d ^ ((n : ℝ) / L)) ^ (2 : ℕ) =
      spinCharge d ^ (2 * (n : ℝ) / L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    congr 1
    push_cast
    ring
  have hBi : (spinCharge d ^ (1 / 2 : ℝ)) ^ b = spinCharge d ^ ((b : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    congr 1
    ring
  have hPow (x : ℝ) (m : ℕ) : (x ^ m) ^ (2 : ℕ) = (x ^ (2 : ℕ)) ^ m := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
  unfold wideSharpSpinWeight
  simp only [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (96 : ℝ)), hSeam, hPow,
    Real.sq_sqrt hp, Real.sq_sqrt hK2, inv_pow, Real.sq_sqrt hd.le, hHalf, hBi,
    Real.rpow_add (zero_lt_one.trans_le (deletion_spinCharge_one_le hd.le))]
  ring

private theorem wideSharpSupport_product {d q : ℝ} (hd : 4 < d) (L n b : ℕ) :
    wideSharpSpinWeight d q L n b *
      (cavityCharge (d ^ 2) ^ (n + b) * cavityCharge d ^ (3 * (b : ℝ) / 2 + 10 * (n : ℝ) / L)) =
      Real.sqrt 96 * (readoutWideSeamCharge d ^ ((n : ℝ) / L) *
        readoutWideSizeCharge d q ^ n * wideEdgeCharge d ^ b) := by
  have hd₀ : 0 < d := by linarith
  have hc : 0 < cavityCharge d := zero_lt_one.trans_le (one_le_cavityCharge_of_large hd)
  have hcn : (cavityCharge d ^ (10 : ℕ)) ^ ((n : ℝ) / L) =
      cavityCharge d ^ (10 * (n : ℝ) / L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    push_cast
    ring
  have hcb : (Real.sqrt (cavityCharge d) * cavityCharge d) ^ b =
      cavityCharge d ^ (3 * (b : ℝ) / 2) := by
    calc
      _ = (cavityCharge d ^ (1 / 2 : ℝ) * cavityCharge d ^ (1 : ℝ)) ^ b := by
        simp only [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hc, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
        congr 1
        ring
  unfold wideSharpSpinWeight readoutWideSeamCharge readoutWideSizeCharge wideEdgeCharge edgeCharge
  rw [Real.mul_rpow (zero_le_one.trans (deletion_spinCharge_one_le hd₀.le)) (pow_nonneg hc.le _),
    hcn, Real.rpow_add hc, pow_add]
  have hE :
      (spinCharge d ^ (1 / 4 : ℝ) * Real.sqrt (cavityCharge d) * cavityCharge (d ^ 2) /
        Real.sqrt d * cavityCharge d) =
      ((Real.sqrt d)⁻¹ * spinCharge d ^ (1 / 4 : ℝ)) * cavityCharge (d ^ 2) *
        (Real.sqrt (cavityCharge d) * cavityCharge d) := by
    rw [div_eq_mul_inv]
    ring
  simp only [hE, ← hcb, mul_pow]
  ring

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]

/-- The coarse neighborhood estimate suffices for the sharp large-D
rate. The only analytic input here is the single-support spin moment. -/
theorem torus_wide_sharpExteriorContribution_charge {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (L4 : 4 ≤ L) (d : ℕ) (hd : 4 < d)
    (h : TorusVertex L L → Option (Fin 2)) (B S : Finset (TorusVertex L L))
    (v : TorusVertex L L) (a : Fin 2) (hv : v ∈ S) (hv' : h v = none)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (hSB : ¬ S ⊆ B) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    let b := supportBoundaryCount Q S
    let D := ((d + 1 : ℕ) : ℝ)
    (∫⁻ x, deletionSharpActivity q h B S v a x ^ (2 : ℕ) ∂gaussianGraphLaw Q (d + 1) 2) ≤
      ENNReal.ofReal (wideSharpSpinWeight D q L S.card b ^ 2) →
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a)
      ∂gaussianGraphLaw Q (d + 1) 2) ≤
      ENNReal.ofReal ((nativePathConditionalCost (d + 1)).toReal ^ (1 / 4 : ℝ) * Real.sqrt 96 *
        (readoutWideSeamCharge D ^ ((S.card : ℝ) / L) *
          readoutWideSizeCharge D q ^ S.card * wideEdgeCharge D ^ b)) *
      ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw Q (d + 1) 2 := by
  intro Q b D hAct
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let W := closedSupportNeighborhood Q S
  let s := wideSharpSpinWeight D q L S.card b
  have hD : 4 < D := by
    change 4 < ((d + 1 : ℕ) : ℝ)
    exact_mod_cast (show 4 < d + 1 by omega)
  have hD₀ : 0 < D := by linarith
  have hs := wideSharpSpinWeight_nonneg (q := q) hD₀.le L S.card b
  have hRaw := torus_sharpExteriorContribution_charge hq hq₁ L4 d hd h B S v a hv hv' hS hSB
    (ENNReal.ofReal (s ^ 2)) hAct
  have hDegree (u : TorusVertex L L) : Q.degree u = 4 := torus_degree_four u
  have hB : (supportBoundaryCount Q W : ℝ) ≤ 3 * (b : ℝ) := by
    exact_mod_cast closedSupportNeighborhood_boundary_le Q S hDegree
  have hN : (W.card : ℝ) ≤ 5 * (S.card : ℝ) := by
    exact_mod_cast closedSupportNeighborhood_card_le_five_mul Q S hDegree
  have hExp : (supportBoundaryCount Q W : ℝ) / 2 + 2 * (W.card : ℝ) / L ≤
      3 * (b : ℝ) / 2 + 10 * (S.card : ℝ) / L := by
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    linarith [div_le_div_of_nonneg_right (show 2 * (W.card : ℝ) ≤ 10 * (S.card : ℝ) by linarith) hL]
  have hC := zero_le_one.trans (one_le_cavityCharge_of_large hD)
  have hC2 := zero_le_one.trans (one_le_cavityCharge_of_large (show 4 < D ^ 2 by nlinarith))
  have hBase : 1 ≤ ENNReal.ofReal (cavityCharge D) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_cavityCharge_of_large hD)
  have hPower := ENNReal.rpow_le_rpow_of_exponent_le hBase hExp
  have hSqrt : (ENNReal.ofReal (s ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal s := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg s) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hs]
  let seed := nativePathConditionalCost (d + 1)
  have hSeed : seed ^ (1 / 4 : ℝ) = ENNReal.ofReal (seed.toReal ^ (1 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (nativePathConditionalCost_finite hd).ne]
  have hFinal : ((ENNReal.ofReal (s ^ 2)) ^ (1 / 2 : ℝ) * seed ^ (1 / 4 : ℝ) *
      ((ENNReal.ofReal (cavityCharge (D ^ 2))) ^ (S.card + b) *
        (ENNReal.ofReal (cavityCharge D)) ^ ((supportBoundaryCount Q W : ℝ) / 2 + 2 * (W.card : ℝ) / L))) ≤
      ENNReal.ofReal (seed.toReal ^ (1 / 4 : ℝ) * Real.sqrt 96 *
        (readoutWideSeamCharge D ^ ((S.card : ℝ) / L) *
          readoutWideSizeCharge D q ^ S.card * wideEdgeCharge D ^ b)) := by
    rw [hSqrt, hSeed]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower zero_le) zero_le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hC (by positivity), ← ENNReal.ofReal_pow hC2,
      ← ENNReal.ofReal_mul (pow_nonneg hC2 _), ← ENNReal.ofReal_mul hs,
      ← ENNReal.ofReal_mul (mul_nonneg hs (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    congr 1
    calc
      _ = seed.toReal ^ (1 / 4 : ℝ) * (s *
        (cavityCharge (D ^ 2) ^ (S.card + b) * cavityCharge D ^ (3 * (b : ℝ) / 2 + 10 * (S.card : ℝ) / L))) := by ring
      _ = _ := by rw [wideSharpSupport_product hD]; ring
  exact hRaw.trans (mul_le_mul_of_nonneg_right hFinal zero_le)

end PEPSProofs.ReadoutBorn
