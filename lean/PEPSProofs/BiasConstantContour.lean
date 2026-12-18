import PEPSProofs.BiasConstantReduction
import PEPSProofs.BiasConstantRooted
import PEPSProofs.BiasConstantShape
import PEPSProofs.BiasConstantUniformTail

/-! Reduction of the weighted contour sum to the fixed-size count of
`bias:eq:contourcriterion` on the square torus. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

def envelope (D : ℝ) (K : Finset (TorusVertex L L)) : ℝ :=
  activityBound D K.card (supportBoundaryCount (torusGraph L L) K)

def weight (K : Finset (TorusVertex L L)) : ℝ :=
  shapeWeight K.card (supportBoundaryCount (torusGraph L L) K)

private theorem cost_le_weight {D : ℝ} (hD : 0 < D)
    (U : Finset (TorusVertex L L)) (v w : TorusVertex L L)
    (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) (B : Finset (TorusVertex L L)) (hb : B ⊆ U) :
    componentCost B.card (envelope D (insert v (insert w B))) ≤
      (4 * D) ^ (3 / 11 : ℝ) * weight (insert v (insert w B)) := by
  have hw' : w ∉ B := Finset.notMem_mono hb hw
  have hv' : v ∉ insert w B := by simp [hvw, Finset.notMem_mono hb hv]
  rw [envelope, weight, Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem hw']
  exact componentCost_le_shape hD B.card _

/-- The geometric input is independent of the tensors. H accounts for
the seams, and A absorbs fixed placement and counting constants. -/
def SizeEstimate : Prop :=
  ∃ A H : ℝ, 0 < A ∧ 1 ≤ H ∧
    ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
      ∀ (v : TorusVertex m m) (n : ℕ),
      (∑ S : RootedTorusSupport v n, weight S.val) ≤
        A * (contourPrefactor n * ((0.99 : ℝ) * H ^ ((m : ℝ)⁻¹)) ^ n)

theorem rooted_tail (hs : SizeEstimate) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
        ∀ (v : TorusVertex m m) (R : ℕ),
        (∑ n ∈ Finset.Icc R (m * m), ∑ S : RootedTorusSupport v n, weight S.val) ≤
          C * (499 / 500 : ℝ) ^ R := by
  obtain ⟨A, H, ha, hh, hc⟩ := hs
  obtain ⟨C, hC, htail⟩ := uniform_tail (base := 0.99) (ρ := 499 / 500)
    (by norm_num) (by norm_num) (by norm_num) hh
  refine ⟨A * C, mul_pos ha hC, ?_⟩
  intro m _ _ _ hm v R
  refine (Finset.sum_le_sum fun n _ ↦ hc m hm v n).trans ?_
  rw [← Finset.mul_sum, mul_assoc A]
  exact mul_le_mul_of_nonneg_left (htail m R (by omega)) ha.le

/-- One integer for all periods, punctures, and active sets. -/
theorem contour_of_sizeEstimate (hs : SizeEstimate) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
        ContourSum (L := m) (envelope D) C := by
  obtain ⟨M, hM, ht⟩ := rooted_tail hs
  let q := (4 * D) ^ (3 / 11 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨C, hC⟩ := exists_nat_gt (2 * q * M / (6 / 11))
  have hc : 0 < (C : ℝ) := lt_trans (by positivity) hC
  refine ⟨C, by exact_mod_cast hc, ?_⟩
  intro m _ _ _ hm U v w hvw hv hw
  let G := torusGraph m m
  let S := connectedSupports G U v w
  have h1 : (∑ B ∈ S, componentCost B.card (envelope D (insert v (insert w B)))) ≤
      q * (∑ B ∈ S, weight (insert v (insert w B))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun B hb ↦ cost_le_weight hD U v w hvw hv hw B
      (mem_connectedSupports.mp hb).1
  have h2 := (connected_sum_le_rooted U v w hv hw weight
    (fun _ ↦ shapeWeight_nonneg ..)).trans (ht m hm v (G.dist v w))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hq.le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 6 / 11)).trans ?_
  rw [← mul_assoc q, ← mul_assoc 2, ← mul_assoc 2, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hC.le (by positivity)

end PEPSProofs.BiasConstant
