import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! Weighted support count on the actual torus, including the cost of
the two sparse seams. -/

open ManyBody (squareLatticeGraph)
open TNLean.PEPS (TorusVertex torusGraph)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

noncomputable instance rootedTorusSupportFintype (root : TorusVertex L L) (n : ℕ) :
    Fintype (RootedTorusSupport root n) := Fintype.ofFinite _

theorem torusSupport_boundary_le_twice_card_add_two {root : TorusVertex L L} {n : ℕ}
    (S : RootedTorusSupport root n) : supportBoundaryCount (torusGraph L L) S.val ≤ 2 * n + 2 := by
  classical
  have hG := S.property.2.2.card_vert_le_card_edgeSet_add_one
  have hi : n ≤ ((torusGraph L L).induce (S.val : Set (TorusVertex L L))).edgeFinset.card + 1 := by
    change Nat.card ↥S.val ≤ Nat.card ((torusGraph L L).induce (S.val : Set (TorusVertex L L))).edgeSet + 1 at hG
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, S.property.2.1, SimpleGraph.edgeFinset, Set.toFinset_card] using hG
  have hCount := supportBoundaryCount_add_twice_internal (torusGraph L L) S.val
  rw [show (∑ v ∈ S.val, (torusGraph L L).degree v) = 4 * n by
    simp [torus_degree_four, S.property.2.1, Nat.mul_comm]] at hCount
  omega

/-- The padded box has at most `(2*n+2)^2` placements for the first
corner of the outer contour. The other factors are the perimeter
rescaling, seam cost, and one optional word per occupied site. -/
theorem weighted_rootedTorusSupport_le_of_summable (root : TorusVertex L L) (n : ℕ) {t z : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hz' : z ≤ 1)
    (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4))) :
    let a := max 1 (t / z)
    ∑ S : RootedTorusSupport root n, t ^ supportBoundaryCount (torusGraph L L) S.val ≤
      a ^ (2 * n + 2) * z ^ (-(4 * (n : ℝ) / L)) *
        (((2 * n + 2 : ℕ) : ℝ) ^ 2 * elementaryPolygonSeries z * (1 + elementaryPolygonSeries z) ^ n) := by
  classical
  let a := max 1 (t / z)
  let factor := a ^ (2 * n + 2) * z ^ (-(4 * (n : ℝ) / L))
  let N := 2 * n + 1
  let wt (B : ConnectedBoxSupport N N n) := z ^ supportBoundaryCount (squareLatticeGraph N N) B.val
  have ha : 1 ≤ a := le_max_left _ _
  obtain ⟨encode, hi, hEncode⟩ := exists_injective_torus_box_lift root n
  have hTerm (S : RootedTorusSupport root n) : t ^ supportBoundaryCount (torusGraph L L) S.val ≤ factor * wt (encode S) := by
    obtain ⟨f, lift, hf, hLost, hAdj⟩ := hEncode S
    let box := encode S
    let b := supportBoundaryCount (torusGraph L L) S.val
    let b' := supportBoundaryCount (squareLatticeGraph N N) box.val
    have hCharge : b' ≤ b + 2 * (lostIntegerLiftEdges S.val f).card :=
      boxPerimeter_charge_of_sparse_lift S.val box.val box.property.2.1 f lift hf hAdj
    have hL : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
    have hLoss : ((lostIntegerLiftEdges S.val f).card : ℝ) ≤ (2 * (n : ℝ)) / L :=
      (le_div_iff₀ hL).mpr (by exact_mod_cast hLost)
    have hCharge' : (b' : ℝ) - 4 * (n : ℝ) / L ≤ b := by
      have hR : (b' : ℝ) ≤ b + 2 * ((lostIntegerLiftEdges S.val f).card : ℝ) := by exact_mod_cast hCharge
      have hLoss' := mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 2)
      rw [show 2 * (2 * (n : ℝ) / L) = 4 * n / L by ring] at hLoss'
      linarith only [hR, hLoss']
    have hTow : t ≤ a * z := (div_le_iff₀ hz).mp (le_max_right _ _)
    have hPow : z ^ b ≤ z ^ (-(4 * (n : ℝ) / L)) * z ^ b' := by
      rw [← Real.rpow_natCast z b, ← Real.rpow_natCast z b', ← Real.rpow_add hz]
      exact Real.rpow_le_rpow_of_exponent_ge hz hz' (by linarith only [hCharge'])
    calc
      _ ≤ (a * z) ^ b := pow_le_pow_left₀ ht hTow _
      _ = a ^ b * z ^ b := mul_pow _ _ _
      _ ≤ a ^ (2 * n + 2) * (z ^ (-(4 * (n : ℝ) / L)) * z ^ b') :=
        mul_le_mul (pow_le_pow_right₀ ha (torusSupport_boundary_le_twice_card_add_two S)) hPow
          (by positivity) (pow_nonneg (by linarith only [ha]) _)
      _ = _ := by dsimp only [factor, wt, b', box]; rw [mul_assoc]
  have hBox := weighted_connectedBoxSupport_le_of_summable (w := N) (h := N) (n := n) (by omega) (by omega) hz.le hs
  have hCorners : (Fintype.card (DualCorner N N) : ℝ) = (((2 * n + 2 : ℕ) : ℝ) ^ 2) := by
    simp [N, pow_two, Nat.add_assoc]
  rw [hCorners] at hBox
  change _ ≤ factor * _
  calc
    _ ≤ ∑ S : RootedTorusSupport root n, factor * wt (encode S) := Finset.sum_le_sum fun S _ ↦ hTerm S
    _ = factor * ∑ B ∈ Finset.univ.image encode, wt B := by
      rw [← Finset.mul_sum, Finset.sum_image (fun _ _ _ _ he ↦ hi he)]
    _ ≤ factor * ∑ B : ConnectedBoxSupport N N n, wt B := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ pow_nonneg hz.le _) (by
        dsimp only [factor]
        positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hBox (by dsimp only [factor]; positivity)

theorem weighted_rootedTorusSupport_le (root : TorusVertex L L) (n : ℕ) {t z : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hz' : z ≤ 5 / 32) :
    let a := max 1 (t / z)
    ∑ S : RootedTorusSupport root n, t ^ supportBoundaryCount (torusGraph L L) S.val ≤
      a ^ (2 * n + 2) * z ^ (-(4 * (n : ℝ) / L)) *
        (((2 * n + 2 : ℕ) : ℝ) ^ 2 * elementaryPolygonSeries z * (1 + elementaryPolygonSeries z) ^ n) :=
  weighted_rootedTorusSupport_le_of_summable root n ht hz (hz'.trans (by norm_num))
    (summable_elementaryPolygonWeights hz.le hz')

end PEPSProofs.ReadoutBorn
