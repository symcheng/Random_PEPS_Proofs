import PEPSProofs.ReadoutDeletionWideSupport
import PEPSProofs.ReadoutContourCountFiniteDDilation

/-! With the sharp closed-neighborhood perimeter, the same four-copy
moment gives the manuscript's finite-D edge and seam charges. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

def readoutFiniteSeamCharge (d : ℝ) : ℝ := spinCharge d * cavityCharge d ^ (12 : ℕ)

theorem readoutFiniteSeamCharge_one_le {d : ℝ} (hd : 4 < d) : 1 ≤ readoutFiniteSeamCharge d :=
  one_le_mul_of_one_le_of_one_le (deletion_spinCharge_one_le (by linarith))
    (one_le_pow₀ (one_le_cavityCharge_of_large hd))

private theorem finiteSharpSupport_product {d q : ℝ} (hd : 4 < d) (L n b : ℕ) :
    wideSharpSpinWeight d q L n b *
      (cavityCharge (d ^ 2) ^ (n + b) * cavityCharge d ^ ((b : ℝ) / 2 + 4 + 12 * (n : ℝ) / L)) =
      (Real.sqrt 96 * cavityCharge d ^ (4 : ℕ)) * (readoutFiniteSeamCharge d ^ ((n : ℝ) / L) *
        readoutWideSizeCharge d q ^ n * edgeCharge d ^ b) := by
  have hc : 0 < cavityCharge d := zero_lt_one.trans_le (one_le_cavityCharge_of_large hd)
  have hk : 0 ≤ spinCharge d := zero_le_one.trans (deletion_spinCharge_one_le (by linarith))
  have hcn : (cavityCharge d ^ (12 : ℕ)) ^ ((n : ℝ) / L) =
      cavityCharge d ^ (12 * (n : ℝ) / L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    push_cast
    ring
  have hcb : Real.sqrt (cavityCharge d) ^ b = cavityCharge d ^ ((b : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hE :
      spinCharge d ^ (1 / 4 : ℝ) * Real.sqrt (cavityCharge d) * cavityCharge (d ^ 2) /
        Real.sqrt d =
      ((Real.sqrt d)⁻¹ * spinCharge d ^ (1 / 4 : ℝ)) * cavityCharge (d ^ 2) *
        Real.sqrt (cavityCharge d) := by
    rw [div_eq_mul_inv]
    ring
  unfold wideSharpSpinWeight readoutFiniteSeamCharge readoutWideSizeCharge edgeCharge
  rw [Real.mul_rpow hk (pow_nonneg hc.le _), hcn, Real.rpow_add hc,
    Real.rpow_add hc, pow_add, ← Real.rpow_natCast _ (4 : ℕ), hE]
  simp only [mul_pow, hcb]
  ring

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The sharp bound for the common four-copy support estimate used for
the three finite-D rows with D at least 12, 13 and 16. -/
theorem torus_finite_sharpExteriorContribution_charge {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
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
      ENNReal.ofReal ((nativePathConditionalCost (d + 1)).toReal ^ (1 / 4 : ℝ) *
        (Real.sqrt 96 * cavityCharge D ^ (4 : ℕ)) *
        (readoutFiniteSeamCharge D ^ ((S.card : ℝ) / L) *
          readoutWideSizeCharge D q ^ S.card * edgeCharge D ^ b)) *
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
  have hB : (supportBoundaryCount Q W : ℝ) ≤ (b : ℝ) + 8 + 4 * (S.card : ℝ) / L :=
    torus_closedNeighborhood_perimeter_le S ⟨v, hv⟩ hS
  have hN : (W.card : ℝ) ≤ 5 * (S.card : ℝ) := by
    exact_mod_cast closedSupportNeighborhood_card_le_five_mul Q S torus_degree_four
  have hExp : (supportBoundaryCount Q W : ℝ) / 2 + 2 * (W.card : ℝ) / L ≤
      (b : ℝ) / 2 + 4 + 12 * (S.card : ℝ) / L := by
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ ((b : ℝ) + 8 + 4 * (S.card : ℝ) / L) / 2 + 10 * (S.card : ℝ) / L :=
        add_le_add (div_le_div_of_nonneg_right hB (by norm_num))
          (div_le_div_of_nonneg_right (show 2 * (W.card : ℝ) ≤ 10 * (S.card : ℝ) by linarith) hL)
      _ = _ := by ring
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
      ENNReal.ofReal (seed.toReal ^ (1 / 4 : ℝ) * (Real.sqrt 96 * cavityCharge D ^ (4 : ℕ)) *
        (readoutFiniteSeamCharge D ^ ((S.card : ℝ) / L) *
          readoutWideSizeCharge D q ^ S.card * edgeCharge D ^ b)) := by
    rw [hSqrt, hSeed]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower zero_le) zero_le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hC (by positivity), ← ENNReal.ofReal_pow hC2,
      ← ENNReal.ofReal_mul (pow_nonneg hC2 _), ← ENNReal.ofReal_mul hs,
      ← ENNReal.ofReal_mul (mul_nonneg hs (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    congr 1
    calc
      _ = seed.toReal ^ (1 / 4 : ℝ) * (s *
        (cavityCharge (D ^ 2) ^ (S.card + b) * cavityCharge D ^ ((b : ℝ) / 2 + 4 + 12 * (S.card : ℝ) / L))) := by ring
      _ = _ := by rw [finiteSharpSupport_product hD]; ring
  exact hRaw.trans (mul_le_mul_of_nonneg_right hFinal zero_le)

end PEPSProofs.ReadoutBorn
