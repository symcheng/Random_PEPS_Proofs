import PEPSProofs.ReadoutContourCountTorusSum
import PEPSProofs.ReadoutSupportTail

/-! Transfer the normalized hole-weighted polygon law to a torus. The
Euler comparison across the sparse lift supplies the fugacity seam loss. -/

open ManyBody (squareLatticeGraph)
open TNLean.PEPS (TorusVertex torusGraph squareLatticeGraph_connected)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The (P_0) weight of the manuscript before substituting the constants. -/
def readoutEightPolygonMass (z u g : ℝ) (χ : Finset (TorusVertex L L) → ℝ)
    (S : Finset (TorusVertex L L)) : ℝ :=
  z ^ supportBoundaryCount (torusGraph L L) S * u ^ (-χ S) / (1 + u * g) ^ S.card

set_option maxHeartbeats 1200000 in
/-- The normalized polygon law has no exponential area cost. The seam
factor accounts for the lost perimeter edges and the change of Euler
characteristic between a shape and its planar lift. -/
theorem readoutEight_polygonMass_sum_le_of_liftEuler (root : TorusVertex L L) (n : ℕ)
    {z u g : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hg : elementaryPolygonSeries z ≤ g) (χ : Finset (TorusVertex L L) → ℝ)
    (encode : RootedTorusSupport root n → ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n)
    (hInj : Function.Injective encode)
    (hLift : ∀ (S : RootedTorusSupport root n),
      ∃ (f : S.val → ℤ × ℤ) (lift : S.val ≃ (encode S).val),
        (∀ a, integerTorusProjection (f a) = a.val) ∧
        (lostIntegerLiftEdges S.val f).card * L ≤ 2 * n ∧
        (∀ a b, (squareLatticeGraph (2 * n + 1) (2 * n + 1)).Adj
          (lift a).val (lift b).val ↔ integerSquareGraph.Adj (f a) (f b)) ∧
        χ S.val + (connectedBoxSupportHoleCount (encode S) : ℝ) ≤ 1 + 2 * (n : ℝ) / L) :
    (∑ S : RootedTorusSupport root n, readoutEightPolygonMass z u g χ S.val) ≤
      (4 * g / u) * (contourPrefactor n * ((z ^ (-4 : ℝ) * u ^ (-2 : ℝ)) ^ ((L : ℝ)⁻¹)) ^ n) := by
  classical
  let N := 2 * n + 1
  let G := elementaryPolygonSeries z
  let wp (B : ConnectedBoxSupport N N n) :=
    z ^ supportBoundaryCount (squareLatticeGraph N N) B.val * u ^ connectedBoxSupportHoleCount B
  let seam := z ^ (-4 : ℝ) * u ^ (-2 : ℝ)
  let factor := u⁻¹ * (seam ^ ((L : ℝ)⁻¹)) ^ n
  have hG₀ : 0 ≤ G := elementaryPolygonSeries_nonneg hz.le
  have hg₀ : 0 ≤ g := hG₀.trans hg
  have hNorm : 0 < (1 + u * g) ^ n := by positivity
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hFactor : factor = z ^ (-(4 * (n : ℝ) / L)) * u ^ (-(1 + 2 * (n : ℝ) / L)) := by
    dsimp only [factor, seam]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hz.le, ← Real.rpow_mul hu.le]
    rw [show (-4 : ℝ) * ((↑L)⁻¹ * ↑n) = -(4 * (n : ℝ) / L) by ring,
      show (-2 : ℝ) * ((↑L)⁻¹ * ↑n) = -(2 * (n : ℝ) / L) by ring]
    rw [show -(1 + 2 * (n : ℝ) / L) = -1 + -(2 * (n : ℝ) / L) by ring,
      Real.rpow_add hu, Real.rpow_neg_one]
    ring
  have hTerm (S : RootedTorusSupport root n) :
      z ^ supportBoundaryCount (torusGraph L L) S.val * u ^ (-χ S.val) ≤ factor * wp (encode S) := by
    obtain ⟨f, lift, hf, hLost, hAdj, hEulerR⟩ := hLift S
    let b := supportBoundaryCount (torusGraph L L) S.val
    let b' := supportBoundaryCount (squareLatticeGraph N N) (encode S).val
    have hLostR : ((lostIntegerLiftEdges S.val f).card : ℝ) ≤ (2 * (n : ℝ)) / L :=
      (le_div_iff₀ hL).2 (by exact_mod_cast hLost)
    have hCharge : b' ≤ b + 2 * (lostIntegerLiftEdges S.val f).card :=
      boxPerimeter_charge_of_sparse_lift S.val (encode S).val (encode S).property.2.1 f lift hf hAdj
    have hChargeR : (b' : ℝ) ≤ b + 2 * ((lostIntegerLiftEdges S.val f).card : ℝ) := by
      exact_mod_cast hCharge
    have hPerimeter : z ^ b ≤ z ^ (-(4 * (n : ℝ) / L)) * z ^ b' := by
      rw [← Real.rpow_natCast z b, ← Real.rpow_natCast z b', ← Real.rpow_add hz]
      apply Real.rpow_le_rpow_of_exponent_ge hz hz₁
      have hMul := mul_le_mul_of_nonneg_left hLostR (by norm_num : (0 : ℝ) ≤ 2)
      rw [show 2 * (2 * (n : ℝ) / L) = 4 * n / L by ring] at hMul
      linarith only [hMul, hChargeR]
    have hHoles : u ^ (-χ S.val) ≤
        u ^ (-(1 + 2 * (n : ℝ) / L)) * u ^ connectedBoxSupportHoleCount (encode S) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]
      apply Real.rpow_le_rpow_of_exponent_ge hu hu₁
      linarith
    change z ^ b * u ^ (-χ S.val) ≤ _
    calc
      _ ≤ (z ^ (-(4 * (n : ℝ) / L)) * z ^ b') *
          (u ^ (-(1 + 2 * (n : ℝ) / L)) * u ^ connectedBoxSupportHoleCount (encode S)) :=
        mul_le_mul hPerimeter hHoles (by positivity) (by positivity)
      _ = _ := by rw [hFactor]; dsimp only [wp, b']; ring
  have hB : 0 < N := by dsimp [N]; omega
  have hBox := weighted_connectedBoxSupport_fugacity_le_of_perimeter_of_summable
    (w := N) (h := N) (n := n) hB hB (squareLatticeGraph_connected hB hB)
    hz.le hu.le hs boxPerimeter_eq_supportBoundaryCount
  have hCorners : (Fintype.card (DualCorner N N) : ℝ) ≤ 4 * contourPrefactor n := by
    have hEq : (Fintype.card (DualCorner N N) : ℝ) = (((2 * n + 2 : ℕ) : ℝ) ^ 2) := by
      simp [N, pow_two, Nat.add_assoc]
    rw [hEq]
    have hSides : (((2 * n + 2 : ℕ) : ℝ)) ≤ 2 * (2 * (n : ℝ) + 1) := by push_cast; linarith
    refine (pow_le_pow_left₀ (by positivity) hSides 2).trans_eq ?_
    unfold contourPrefactor
    ring
  have hPow : (1 + u * G) ^ n ≤ (1 + u * g) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hg hu.le]) n
  have hBox' : (∑ B : ConnectedBoxSupport N N n, wp B) ≤
      4 * contourPrefactor n * g * (1 + u * g) ^ n := by
    refine hBox.trans (mul_le_mul (mul_le_mul hCorners hg hG₀ (by unfold contourPrefactor; positivity))
      hPow (by positivity) (by unfold contourPrefactor; positivity))
  have hCard (S : RootedTorusSupport root n) : S.val.card = n := S.property.2.1
  simp only [readoutEightPolygonMass, hCard, ← Finset.sum_div]
  apply (div_le_iff₀ hNorm).2
  change _ ≤ (4 * g / u) * (contourPrefactor n * (seam ^ ((L : ℝ)⁻¹)) ^ n) * (1 + u * g) ^ n
  calc
    _ ≤ ∑ S : RootedTorusSupport root n, factor * wp (encode S) := Finset.sum_le_sum fun S _ ↦ hTerm S
    _ = factor * ∑ B ∈ Finset.univ.image encode, wp B := by
      rw [← Finset.mul_sum, Finset.sum_image (fun _ _ _ _ he ↦ hInj he)]
    _ ≤ factor * (∑ B : ConnectedBoxSupport N N n, wp B) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun B _ _ ↦ by dsimp [wp]; positivity)) (by dsimp [factor, seam]; positivity)
    _ ≤ factor * (4 * contourPrefactor n * g * (1 + u * g) ^ n) :=
      mul_le_mul_of_nonneg_left hBox' (by dsimp [factor, seam]; positivity)
    _ = _ := by dsimp only [factor]; ring

end PEPSProofs.ReadoutBorn
