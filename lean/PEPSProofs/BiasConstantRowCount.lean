import PEPSProofs.BiasConstantCounts
import PEPSProofs.BiasConstantDirections
import PEPSProofs.BiasConstantPinnedMass
import PEPSProofs.BiasConstantRingSum
import PEPSProofs.BiasConstantRowPrice
import PEPSProofs.BiasConstantRowTrace
import PEPSProofs.ReadoutContourCountFiniteDDilation

/-! Markov bound from `fd:sec:sevencount` with the parameters of
`bias:eq:contourcriterion`. The unnormalized row and column laws each
have total mass at most two on the whole torus. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "G" => torusGraph L L
local notation "V" => TorusVertex L L

private def directionWeight (S : Finset V) (e : Equiv.Perm V) : ℝ :=
  (2 / 5 : ℝ) ^ S.card * (3 / 5 : ℝ) ^ (neighborhoodRing G S).card *
    (∏ v, fixedRatio G S v (e v))

private theorem fixedRatio_pos (S : Finset V) (v w : V) :
    0 < fixedRatio G S v w := by
  unfold fixedRatio
  split_ifs <;> norm_num

private theorem directionWeight_pos (S : Finset V) (e : Equiv.Perm V) :
    0 < directionWeight S e := by
  exact mul_pos (by positivity) (Finset.prod_pos (fun v _ ↦ fixedRatio_pos S v (e v)))

private theorem log_fixedRatio (S : Finset V) (v w : V) :
    Real.log (fixedRatio G S v w) =
      ringCost G S (Real.log (21 / 16)) (Real.log (19 / 24)) (Real.log (41 / 36)) v w := by
  unfold fixedRatio ringCost
  split_ifs <;> simp

private theorem log_direction (S : Finset V) (e : Equiv.Perm V) :
    Real.log (directionWeight S e) =
      S.card * Real.log (2 / 5) + (neighborhoodRing G S).card * Real.log (3 / 5) +
        ∑ v, ringCost G S (Real.log (21 / 16)) (Real.log (19 / 24))
          (Real.log (41 / 36)) v (e v) := by
  have h := fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ (fixedRatio_pos S v (e v)).ne'
  rw [directionWeight, Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr h),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_prod h]
  simp_rw [log_fixedRatio]

variable [Fact (2 < L)]

private theorem log_directions (S : Finset V) :
    let b : ℝ := supportBoundaryCount G S
    let β : ℝ := (neighborhoodRing G S).card
    let d : ℝ := supportBoundaryCount G (closedSupportNeighborhood G S)
    (Real.log (directionWeight S east) + Real.log (directionWeight S north)) / 2 =
      S.card * Real.log (2 / 5) + β * Real.log (3 / 5) +
        ((4 * (S.card : ℝ) - b) * Real.log (21 / 16) + (2 * b) * Real.log (19 / 24) +
          (4 * β - b - d) * Real.log (41 / 36)) / 4 := by
  dsimp only
  rw [log_direction, log_direction, ← ring_sum G S _ _ _ torus_degree_four,
    directions_sum _ (ringCost_symm G S _ _ _)]
  ring

private theorem row_weight_le {root : V} {n : ℕ} (S : RootedTorusSupport root n) :
    countTerm rowWeight S.val ≤
      (41 / 36 : ℝ) ^ (2 + (n : ℝ) / L) *
        Real.sqrt (directionWeight S.val east * directionWeight S.val north) := by
  have he := directionWeight_pos S.val east
  have hn := directionWeight_pos S.val north
  have hw : 0 < countTerm rowWeight S.val := by unfold countTerm rowWeight; positivity
  apply (Real.log_le_log_iff hw (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_sqrt (by positivity), Real.log_mul he.ne' hn.ne', log_directions]
  have hper := torus_closedNeighborhood_perimeter_le S.val ⟨root, S.property.1⟩ S.property.2.2
  rw [S.property.2.1, mul_div_assoc] at hper
  exact row_log_bound S.val.card _ _ _ _ (neighborhoodRing_card_le G S.val) hper

private theorem direction_sum_le (root : V) (n : ℕ) (e : Equiv.Perm V)
    (he : ∀ v, (G).Adj v (e v))
    (h : (∑ x : V → Bool, ∏ v, rowKernel (x v) (x (e v))) ≤ 2) :
    (∑ S : RootedTorusSupport root n, directionWeight S.val e) ≤ 2 := by
  have hp := fun x : V → Bool ↦
    (Finset.prod_pos (s := Finset.univ) fun v _ ↦ rowKernel_pos (x v) (x (e v))).le
  refine le_trans ?_ ((sum_prescribed_le root n _ hp).trans h)
  exact Finset.sum_le_sum fun S _ ↦ pinned_mass G S.val e he

private theorem row_weight_sum (root : V) (n : ℕ) :
    (∑ S : RootedTorusSupport root n, countTerm rowWeight S.val) ≤
      (41 / 36 : ℝ) ^ (2 + (n : ℝ) / L) * 2 := by
  refine (Finset.sum_le_sum fun S _ ↦ row_weight_le S).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := direction_sum_le root n east east_adj row_mass
  have hn := direction_sum_le root n north north_adj column_mass
  calc
    _ ≤ ∑ S : RootedTorusSupport root n,
        (directionWeight S.val east + directionWeight S.val north) / 2 := by
      refine Finset.sum_le_sum fun S _ ↦ Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
      · exact div_nonneg (add_nonneg (directionWeight_pos _ _).le
          (directionWeight_pos _ _).le) (by norm_num)
      · nlinarith [sq_nonneg (directionWeight S.val east - directionWeight S.val north)]
    _ ≤ _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith

/-- Markov summation over the actual torus. This input to the
interpolation requires no count or probability hypothesis. -/
theorem rowCount : RowCount := by
  refine ⟨2 * (41 / 36 : ℝ) ^ 2, 41 / 36, by norm_num, by norm_num, ?_⟩
  intro m _ _ _ _ root n
  refine (row_weight_sum root n).trans ?_
  rw [countScale, Real.rpow_add (by norm_num : (0 : ℝ) < 41 / 36), Real.rpow_two,
    div_eq_mul_inv (n : ℝ), mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]
  have hp : 1 ≤ contourPrefactor n := by
    unfold contourPrefactor
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc
    _ = 2 * (41 / 36 : ℝ) ^ 2 * (1 * ((41 / 36 : ℝ) ^ ((m : ℝ)⁻¹)) ^ n) := by ring
    _ ≤ _ := by gcongr

end PEPSProofs.BiasConstant
