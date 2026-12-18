import PEPSProofs.ReadoutContourCountTorusSum
import PEPSProofs.ReadoutContourCountWideRate
import PEPSProofs.ReadoutSupportTail

/-! Sum the actual torus supports at the limiting large-bond rate. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private theorem weightedTorusSizeBound {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (root : TorusVertex L L) (n : ℕ) {x t z H : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hz : 0 < z)
    (hz' : z ≤ 1) (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hH : 1 ≤ H) :
    let a := max 1 (t / z)
    let G := elementaryPolygonSeries z
    let base := x * (1 + G) * a ^ 2
    let seam := H * z ^ (-4 : ℝ)
    ∑ S : RootedTorusSupport root n,
      H ^ ((n : ℝ) / L) * x ^ n * t ^ supportBoundaryCount (torusGraph L L) S.val ≤
      (4 * (1 + G) * a ^ 2) * (contourPrefactor n * (base * seam ^ ((L : ℝ)⁻¹)) ^ n) := by
  classical
  let a := max 1 (t / z)
  let G := elementaryPolygonSeries z
  let base := x * (1 + G) * a ^ 2
  let seam := H * z ^ (-4 : ℝ)
  let K := (((2 * n + 2 : ℕ) : ℝ) ^ 2)
  have ha : 1 ≤ a := le_max_left _ _
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hG : 0 ≤ G := elementaryPolygonSeries_nonneg hz.le
  have hPowA : a ^ (2 * n + 2) = a ^ 2 * (a ^ 2) ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_comm]
  have hPowH : H ^ ((n : ℝ) / L) = (H ^ ((L : ℝ)⁻¹)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH₀.le]
    congr 1
    ring
  have hPowZ : z ^ (-(4 * (n : ℝ) / L)) = ((z ^ (-4 : ℝ)) ^ ((L : ℝ)⁻¹)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le]
    congr 1
    ring
  have hK : K ≤ 4 * contourPrefactor n := by
    dsimp only [K, contourPrefactor]
    push_cast
    have hside : 2 * (n : ℝ) + 2 ≤ 2 * (2 * (n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) hside 2
  have hCoeff : K * G * a ^ 2 ≤ (4 * (1 + G) * a ^ 2) * contourPrefactor n := by
    calc
      _ ≤ (4 * contourPrefactor n) * (1 + G) * a ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK (by linarith) hG (by unfold contourPrefactor; positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hEq : H ^ ((n : ℝ) / L) * x ^ n *
      (a ^ (2 * n + 2) * z ^ (-(4 * (n : ℝ) / L)) * (K * G * (1 + G) ^ n)) =
      (K * G * a ^ 2) * (base * seam ^ ((L : ℝ)⁻¹)) ^ n := by
    rw [hPowH, hPowZ, hPowA]
    unfold base seam
    rw [Real.mul_rpow hH₀.le (Real.rpow_nonneg hz.le _)]
    simp only [mul_pow]
    ring
  change _ ≤ (4 * (1 + G) * a ^ 2) * (contourPrefactor n * (base * seam ^ ((L : ℝ)⁻¹)) ^ n)
  calc
    _ = H ^ ((n : ℝ) / L) * x ^ n * ∑ S : RootedTorusSupport root n, t ^ supportBoundaryCount (torusGraph L L) S.val :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ H ^ ((n : ℝ) / L) * x ^ n *
        (a ^ (2 * n + 2) * z ^ (-(4 * (n : ℝ) / L)) * (K * G * (1 + G) ^ n)) :=
      mul_le_mul_of_nonneg_left (weighted_rootedTorusSupport_le_of_summable root n ht hz hz' hs) (by positivity)
    _ = (K * G * a ^ 2) * (base * seam ^ ((L : ℝ)⁻¹)) ^ n := hEq
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right hCoeff
      have hb : 0 ≤ base := by dsimp only [base]; positivity
      have hs : 0 ≤ seam := by dsimp only [seam]; positivity
      positivity

/-- For any finite selection of sizes at least `R`, sum the actual
connected rooted torus supports with weights `H^(n/L) x^n t^b`. -/
theorem weighted_rootedTorusSupportTail_of_summable {x t z H ρ : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hz : 0 < z)
    (hz' : z ≤ 1) (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hH : 1 ≤ H) (hρ : ρ < 1)
    (hBase : x * (1 + elementaryPolygonSeries z) * max 1 (t / z) ^ 2 < ρ) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ) (sizes : Finset ℕ),
        L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
        ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
          H ^ ((n : ℝ) / L) * x ^ n * t ^ supportBoundaryCount (torusGraph L L) S.val ≤ C * ρ ^ R := by
  let a := max 1 (t / z)
  let G := elementaryPolygonSeries z
  let base := x * (1 + G) * a ^ 2
  let seam := H * z ^ (-4 : ℝ)
  let K := 4 * (1 + G) * a ^ 2
  have ha : 1 ≤ a := le_max_left _ _
  have hG : 0 ≤ G := elementaryPolygonSeries_nonneg hz.le
  have hK : 0 < K := by dsimp only [K]; positivity
  have hPos : 0 < base := by dsimp only [base]; positivity
  have hSeam : 1 ≤ seam := one_le_mul_of_one_le_of_one_le hH
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz' (by norm_num))
  obtain ⟨L₀, C, hC, hTail⟩ := contourSupportTail hPos hBase hρ hSeam
  refine ⟨L₀, K * C, mul_pos hK hC, ?_⟩
  intro L _ _ _ root R sizes hL hSizes
  calc
    _ ≤ ∑ n ∈ sizes, K * (contourPrefactor n * (base * seam ^ ((L : ℝ)⁻¹)) ^ n) :=
      Finset.sum_le_sum fun n _ ↦ weightedTorusSizeBound root n hx ht hz hz' hs hH
    _ = K * ∑ n ∈ sizes, contourPrefactor n * (base * seam ^ ((L : ℝ)⁻¹)) ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hTail L R sizes hL hSizes) hK.le).trans_eq (mul_assoc _ _ _).symm

theorem weighted_rootedTorusSupportTail {x t z H ρ : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hz : 0 < z)
    (hz' : z ≤ 5 / 32) (hH : 1 ≤ H) (hρ : ρ < 1)
    (hBase : x * (1 + elementaryPolygonSeries z) * max 1 (t / z) ^ 2 < ρ) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ) (sizes : Finset ℕ),
        L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
        ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
          H ^ ((n : ℝ) / L) * x ^ n * t ^ supportBoundaryCount (torusGraph L L) S.val ≤ C * ρ ^ R :=
  weighted_rootedTorusSupportTail_of_summable hx ht hz (hz'.trans (by norm_num))
    (summable_elementaryPolygonWeights hz.le hz') hH hρ hBase

/-- At the manuscript high-bond noise threshold, the actual torus
support sum decays at `exp(-λ/8)` with no further geometric premise. -/
theorem largeBond_weighted_rootedTorusSupportTail {d q H : ℝ} (hd : 64 ≤ d)
    (hDecay : 48 ≤ d ^ 2 * decayParameter q) (hH : 1 ≤ H) :
    let x := Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2)) * cavityCharge (d ^ 2)
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ) (sizes : Finset ℕ),
        L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
        ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
          H ^ ((n : ℝ) / L) * x ^ n * wideEdgeCharge d ^ supportBoundaryCount (torusGraph L L) S.val ≤
        C * Real.exp (-decayParameter q / 8) ^ R := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 64)]
  have hD : 4 < d := by linarith
  have hp : 0 < purity q := by unfold purity; nlinarith [sq_nonneg (q - 1 / 2)]
  have hs : 0 < spinCharge (d ^ 2) := by unfold spinCharge; positivity
  have hdSpin : 0 < spinCharge d := by unfold spinCharge; positivity
  have hc : 0 < cavityCharge d := zero_lt_one.trans_le (one_le_cavityCharge_of_large hD)
  have hc₂ : 0 < cavityCharge (d ^ 2) := zero_lt_one.trans_le (one_le_cavityCharge_of_large hd₂)
  have hDecayPos : 0 < decayParameter q := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hn]
  have hRad : largeBondPolygonRadius d ≤ 5 / 32 := by
    have hsqrt : 8 ≤ Real.sqrt d := by
      have h := Real.sqrt_le_sqrt hd
      norm_num at h
      exact h
    unfold largeBondPolygonRadius
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  apply weighted_rootedTorusSupportTail (z := largeBondPolygonRadius d) (by positivity)
    (by unfold wideEdgeCharge edgeCharge; positivity) (by unfold largeBondPolygonRadius; positivity) hRad hH
    (Real.exp_lt_one_iff.mpr (by linarith only [hDecayPos]))
  exact wideSupportRate_lt hd hDecay

end PEPSProofs.ReadoutBorn
