import PEPSProofs.CheckerboardStarPlanarCheckedRow
import PEPSProofs.CheckerboardStarBlackSpectatorPrice
import PEPSProofs.CheckerboardStarMixedMatrix

/-! The two child prices at a black root imply the general stopping
bound after the distance discount. This is the real-valued application
of the twelve rational mixed-frontier comparisons. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

private theorem blackMixedTariff_prices (t : Fin 4) :
    let z := gridTariff true 1 t.val
    z.weight = weight true 1 t.val ∧
      matrixPrice true 1 t.val ≤ z.matrix ∧ 0 ≤ z.matrix ∧
      scalarPrice true 1 t.val ≤ z.scalar ∧ 0 ≤ z.scalar ∧
      crossPrice true 1 t.val ≤ z.cross ∧ 0 ≤ z.cross := by
  decide +kernel +revert

/-- The mixed row retains the general stop price at distances governed
by the witness rate (99999/100000). The matrix and scalar bounds are
in the units of the original parent weight. -/
theorem blackMixedDiscount_le (b : Fin 3) (t : Fin 4) (hFresh : t.val < 3)
    (W X Y : ℝ) (hW : 0 ≤ W) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hMatrix : X ≤ ((whiteGrowth ^ (3 - t.val) * mixedFactor b.val /
      weight true 1 t.val : ℚ) : ℝ) * W)
    (hScalar : Y ≤ ((blackSpectatorRatio ^ b.val * exposedWhiteSignal (3 - t.val) /
      weight true 1 t.val : ℚ) : ℝ) * W) :
    ((matrixPrice true 1 t.val : ℝ) * X + (scalarPrice true 1 t.val : ℝ) * Y +
      (crossPrice true 1 t.val : ℝ) * Real.sqrt (X * Y)) / (99999 / 100000 : ℝ) ≤
      (mixedFactor (b.val + 1) : ℝ) * W := by
  let z := gridTariff true 1 t.val
  let v := whiteGrowth ^ (3 - t.val) * mixedFactor b.val / weight true 1 t.val
  let u := blackSpectatorRatio ^ b.val * exposedWhiteSignal (3 - t.val) / weight true 1 t.val
  let r := rootUpper (v * u)
  obtain ⟨hzWeight, hA, hA₀, hB, hB₀, hG, hG₀⟩ := blackMixedTariff_prices t
  change z.weight = weight true 1 t.val at hzWeight
  have hSquare : (v : ℝ) * (u : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast le_rootUpper_sq (v * u)
  have hRootNonneg : 0 ≤ (r : ℝ) * W :=
    mul_nonneg (by exact_mod_cast rootUpper_nonneg (v * u)) hW
  have hRoot : Real.sqrt (X * Y) ≤ (r : ℝ) * W := by
    have hXY := mul_le_mul hMatrix hScalar hY (hX.trans hMatrix)
    change X * Y ≤ ((v : ℝ) * W) * ((u : ℝ) * W) at hXY
    have hXY' : X * Y ≤ ((r : ℝ) * W) ^ 2 := by
      calc
        _ ≤ ((v : ℝ) * W) * ((u : ℝ) * W) := hXY
        _ = ((v : ℝ) * (u : ℝ)) * W ^ 2 := by ring
        _ ≤ (r : ℝ) ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)
        _ = _ := by ring
    simpa only [Real.sqrt_sq hRootNonneg] using Real.sqrt_le_sqrt hXY'
  have hLinearMatrix := mul_le_mul (show (matrixPrice true 1 t.val : ℝ) ≤ (z.matrix : ℝ) by
    exact_mod_cast hA) hMatrix hX (show 0 ≤ (z.matrix : ℝ) by exact_mod_cast hA₀)
  have hLinearScalar := mul_le_mul (show (scalarPrice true 1 t.val : ℝ) ≤ (z.scalar : ℝ) by
    exact_mod_cast hB) hScalar hY (show 0 ≤ (z.scalar : ℝ) by exact_mod_cast hB₀)
  have hCross := mul_le_mul (show (crossPrice true 1 t.val : ℝ) ≤ (z.cross : ℝ) by
    exact_mod_cast hG) hRoot (Real.sqrt_nonneg _) (show 0 ≤ (z.cross : ℝ) by exact_mod_cast hG₀)
  have hValue : mixedStepCharge (b.val + 1) t.val =
      z.matrix * v + z.scalar * u + z.cross * r := by
    have hi : 3 - t.val ≠ 0 := by omega
    simp [mixedStepCharge, hi, z, v, u, r, show (gridTariff true 1 t.val).weight = _ from hzWeight]
  have hCert : (z.matrix : ℝ) * (v : ℝ) + (z.scalar : ℝ) * (u : ℝ) + (z.cross : ℝ) * (r : ℝ) ≤
      (995 / 1000 : ℝ) * (mixedFactor (b.val + 1) : ℝ) := by
    have hRat : z.matrix * v + z.scalar * u + z.cross * r ≤
        (995 / 1000 : ℚ) * mixedFactor (b.val + 1) :=
      hValue ▸ mixedStepCertificate b t
    have hCast := Rat.cast_mono (K := ℝ) hRat
    push_cast at hCast
    exact hCast
  have hFactor : 0 ≤ (mixedFactor (b.val + 1) : ℝ) := by unfold mixedFactor; positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 99999 / 100000)]
  calc
    _ ≤ (z.matrix : ℝ) * ((v : ℝ) * W) + (z.scalar : ℝ) * ((u : ℝ) * W) +
        (z.cross : ℝ) * ((r : ℝ) * W) := add_le_add (add_le_add hLinearMatrix hLinearScalar) hCross
    _ = ((z.matrix : ℝ) * (v : ℝ) + (z.scalar : ℝ) * (u : ℝ) + (z.cross : ℝ) * (r : ℝ)) * W := by ring
    _ ≤ ((995 / 1000 : ℝ) * (mixedFactor (b.val + 1) : ℝ)) * W :=
      mul_le_mul_of_nonneg_right hCert hW
    _ ≤ _ := by nlinarith [mul_nonneg hFactor hW]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A non-detached black deletion sends the smaller-depth stop prices
back into the parent stopping bound. Scalar children can use the
stronger isolated-star price, expressed by the exposed white signal. -/
theorem blackMixedDiscountedDeletionCharge_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (hDegree : ∀ y, G.degree y ≤ 4)
    (hRootDegree : G.degree x = 4) (hFresh : (c.freshNeighbors x).Nonempty)
    (matrix scalar : Inputs c x → ℝ)
    (hMatrix₀ : ∀ J, 0 ≤ matrix J) (hScalar₀ : ∀ J, 0 ≤ scalar J)
    (hMatrix : ∀ J : Inputs c x, matrix J ≤
      (generalStopPrice (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) black : ℝ))
    (hSignal : (∑ J, scalar J / (inputDivisor c x J : ℝ)) ≤
      (exposedWhiteSignal (c.freshNeighbors x).card : ℝ)) :
    discountedDeletionCharge c black x .mixed matrix scalar ≤ (generalStopPrice c black : ℝ) := by
  let X := ∑ J, matrix J / (inputDivisor c x J : ℝ)
  let U := ∑ J, scalar J / (inputDivisor c x J : ℝ)
  let H := ∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)
  let W : ℝ := (cutWeightPrices c black).prod
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact_mod_cast (cutWeightPrices_prod_pos_of_degree_le_four c black hDegree).le
  have hX : 0 ≤ X := Finset.sum_nonneg fun J _ ↦ div_nonneg (hMatrix₀ J) (Nat.cast_nonneg _)
  have hU : 0 ≤ U := Finset.sum_nonneg fun J _ ↦ div_nonneg (hScalar₀ J) (Nat.cast_nonneg _)
  have hH : 0 ≤ H := Finset.prod_nonneg fun y _ ↦ by exact_mod_cast endpointHaar_nonneg c black y
  have hOne := blackSelected_profile_fst c black hStar hx hBlack
  have hFreshCount := Finset.card_pos.mpr hFresh
  have hProfile := c.profile_fresh_sum x
  have hTraced : (c.profile x).2 < 3 := by omega
  have hFreshEq : (c.freshNeighbors x).card = 3 - (c.profile x).2 := by omega
  have hBlackCount : 0 < (c.blackSelected black).card := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    exact Finset.card_pos.mpr ⟨a, Cut.mem_blackSelected.mpr ⟨ha, by rw [he, hBlack]⟩⟩
  let b : Fin 3 := ⟨(c.blackSelected black).card - 1, by have := hStar.1; omega⟩
  let t : Fin 4 := ⟨(c.profile x).2, by omega⟩
  have hB : b.val + 1 = (c.blackSelected black).card := by dsimp [b]; omega
  have hEmpty : c.selected ≠ ∅ := by
    obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx
    exact Finset.ne_empty_of_mem ha
  have hMatrixBound := realBlackMatrixChildSum_le c black x hStar hx hBlack hColor hDegree matrix hMatrix
  rw [Rat.cast_mul, hFreshEq] at hMatrixBound
  have hHaarBound := blackSpectatorProduct_le c black x hStar hx hBlack hDegree
  have hHaarReal : H ≤
      ((blackSpectatorRatio ^ b.val / weight true 1 t.val : ℚ) : ℝ) * W := by
    change (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) ≤ _
    have hCast := Rat.cast_mono (K := ℝ) hHaarBound
    simpa only [Rat.cast_prod, Rat.cast_mul, b, t, W] using hCast
  have hScalarBound : H * U ≤
      ((blackSpectatorRatio ^ b.val * exposedWhiteSignal (3 - t.val) / weight true 1 t.val : ℚ) : ℝ) *
        W := by
    rw [hFreshEq] at hSignal
    refine (mul_le_mul hHaarReal hSignal hU (hH.trans hHaarReal)).trans_eq ?_
    rw [mul_div_right_comm, Rat.cast_mul]
    change _ = ((blackSpectatorRatio ^ b.val / weight true 1 t.val : ℚ) : ℝ) *
      (exposedWhiteSignal (3 - t.val) : ℝ) * W
    ring
  have hPrice := blackMixedDiscount_le b t hTraced W X (H * U) hW hX (mul_nonneg hH hU)
    hMatrixBound hScalarBound
  simpa only [discountedDeletionCharge, hOne, hBlack, X, H, U, W, t, hB,
    generalStopPrice, ite_eq_right hEmpty, Rat.cast_mul] using hPrice

/-- When no fresh leg remains, the sole matrix child suffices. The
detached row of the same rational certificate gives the parent bound. -/
theorem blackDetachedDiscountedDeletionCharge_le (c : Cut G) (black : V → Bool) (x : V)
    (hStar : c.BlackStar black) (hx : x ∈ c.selected.image Prod.fst) (hBlack : black x = true)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v) (hDegree : ∀ y, G.degree y ≤ 4)
    (hRootDegree : G.degree x = 4) (hFresh : c.freshNeighbors x = ∅)
    (matrix scalar : Inputs c x → ℝ) (hMatrix₀ : ∀ J, 0 ≤ matrix J)
    (hMatrix : ∀ J : Inputs c x, matrix J ≤
      (generalStopPrice (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) black : ℝ)) :
    discountedDeletionCharge c black x .detached matrix scalar ≤ (generalStopPrice c black : ℝ) := by
  let J₀ : Inputs c x := ⟨∅, Finset.empty_mem_powerset _⟩
  let W : ℝ := (cutWeightPrices c black).prod
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact_mod_cast (cutWeightPrices_prod_pos_of_degree_le_four c black hDegree).le
  have hOne := blackSelected_profile_fst c black hStar hx hBlack
  have hProfile := c.profile_fresh_sum x
  rw [hOne, hFresh, Finset.card_empty, hRootDegree] at hProfile
  have hTrace : (c.profile x).2 = 3 := by omega
  obtain ⟨e, he, heRoot⟩ := Finset.mem_image.mp hx
  have hBlackCount : 0 < (c.blackSelected black).card :=
    Finset.card_pos.mpr ⟨e, Cut.mem_blackSelected.mpr ⟨he, by rw [heRoot, hBlack]⟩⟩
  let b : Fin 3 := ⟨(c.blackSelected black).card - 1, by have := hStar.1; omega⟩
  have hB : b.val + 1 = (c.blackSelected black).card := by dsimp [b]; omega
  let quota := mixedFactor b.val / weight true 1 3
  have hAtEmpty : matrix J₀ ≤ ∑ J, matrix J / (inputDivisor c x J : ℝ) := by
    have hAt := Finset.single_le_sum (s := Finset.univ) (f := fun J : Inputs c x ↦
      matrix J / (inputDivisor c x J : ℝ))
      (fun J _ ↦ div_nonneg (hMatrix₀ J) (Nat.cast_nonneg _)) (Finset.mem_univ J₀)
    simpa [inputDivisor, hFresh] using hAt
  have hQuota : matrix J₀ ≤ (quota : ℝ) * W := by
    have hBound := realBlackMatrixChildSum_le c black x hStar hx hBlack hColor hDegree matrix hMatrix
    have hFreshCount : (c.freshNeighbors x).card = 0 := Finset.card_eq_zero.mpr hFresh
    rw [hFreshCount, pow_zero, one_mul, hTrace, Rat.cast_mul] at hBound
    exact hAtEmpty.trans hBound
  have hDetached : 0 ≤ detached true 1 3 := by decide +kernel
  have hGrid : detached true 1 3 ≤ (gridTariff true 1 3).detached :=
    le_gridValue_roundUp _
  have hWeight : (gridTariff true 1 3).weight = weight true 1 3 :=
    (blackMixedTariff_prices (3 : Fin 4)).1
  have hQuota₀ : 0 ≤ quota := by
    have hw : 0 < weight true 1 3 := by decide +kernel
    exact div_nonneg (by unfold mixedFactor; positivity) hw.le
  have hCert : (detached true 1 3 : ℝ) * (quota : ℝ) ≤
      (995 / 1000 : ℝ) * (mixedFactor (b.val + 1) : ℝ) := by
    have hRat : detached true 1 3 * quota ≤ (995 / 1000 : ℚ) * mixedFactor (b.val + 1) := calc
      _ ≤ (gridTariff true 1 3).detached * quota := mul_le_mul_of_nonneg_right hGrid hQuota₀
      _ = mixedStepCharge (b.val + 1) 3 := by
        simp [mixedStepCharge, quota, hWeight, mul_div_assoc]
      _ ≤ _ := mixedStepCertificate b (3 : Fin 4)
    have hCast := Rat.cast_mono (K := ℝ) hRat
    push_cast at hCast
    exact hCast
  have hBound :
      (detached true 1 3 : ℝ) * matrix J₀ / (99999 / 100000 : ℝ) ≤
        (mixedFactor (b.val + 1) : ℝ) * W := by
    have hFactor : 0 ≤ (mixedFactor (b.val + 1) : ℝ) := by unfold mixedFactor; positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 99999 / 100000)]
    calc
      _ ≤ (detached true 1 3 : ℝ) * ((quota : ℝ) * W) :=
        mul_le_mul_of_nonneg_left hQuota (by exact_mod_cast hDetached)
      _ ≤ ((995 / 1000 : ℝ) * (mixedFactor (b.val + 1) : ℝ)) * W := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCert hW
      _ ≤ _ := by nlinarith [mul_nonneg hFactor hW]
  simpa only [discountedDeletionCharge, hOne, hBlack, hTrace, J₀, W, hB,
    generalStopPrice, ite_eq_right (Finset.ne_empty_of_mem he), Rat.cast_mul] using hBound

end PEPSProofs.ReadoutBorn.CheckerboardStar
