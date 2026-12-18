import PEPSProofs.BiasConstantActiveSum
import PEPSProofs.BiasConstantClusterFactor
import PEPSProofs.BiasConstantSingleTrace
import PEPSProofs.BiasConstantGapProduct

/-! The signed connected expansion in `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem exterior_sum (r : ℂ) (x : nativeTorusSamples L 2 2) (A : Finset TV) :
    (∑ c ∈ labels TG A, ∏ u ∈ A, doubleGram (fullPorts L) ∅ r c u (x u)) =
      (pinnedNorm r x A : ℂ) ^ 2 := by
  rw [← sum_active (fullPorts L) (fullPorts_incident L) r x A ∅ (Finset.empty_subset _),
    pinnedNorm_eq_single, sq, Finset.sum_mul_sum, Finset.sum_product]
  simp only [doubleGram, Finset.notMem_empty, ↓reduceIte, Finset.prod_mul_distrib]

theorem gap_cluster_sum (r : ℂ) (x : nativeTorusSamples L 2 2)
    (U : Finset TV) (v w : TV) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    2 * (gap (pinnedNorm r x) U v w : ℂ) =
      ∑ B ∈ U.powerset, clusterWeight (fullPorts L) r x (insert v (insert w U)) v w
        (insert v (insert w B)) := by
  rw [gap_eq_signed (fullPorts L) r x (singleConfigs TG) _ (pinnedNorm_eq_single r x)
    U v w hvw hv hw]
  have hs : ({v,w} : Finset TV) ⊆ insert v (insert w U) := by simp
  unfold signedWeight
  rw [sum_active (fullPorts L) (fullPorts_incident L) r x _ _ hs]
  exact sum_by_cluster (fullPorts L) r x (fullPorts_incident L) U v w hv hw

theorem marked_cluster (r : ℂ) (x : nativeTorusSamples L 2 2)
    (U : Finset TV) (v w : TV) (hv : v ∉ U) (hw : w ∉ U) (B : Finset TV) (hB : B ⊆ U) :
    clusterWeight (fullPorts L) r x (insert v (insert w U)) v w (insert v (insert w B)) =
      markedTerm r x v w B * (pinnedNorm r x (U \ B) : ℂ) ^ 2 := by
  let K := insert v (insert w B)
  have hi : v ∈ K := Finset.mem_insert_self _ _
  have hj : w ∈ K := by simp [K]
  have hK := Finset.insert_subset_insert v (Finset.insert_subset_insert w hB)
  have he : insert v (insert w U) \ K = U \ B := by
    rw [Finset.insert_sdiff_of_mem _ hi, Finset.insert_sdiff_of_mem _ hj]
    ext u
    simp only [K, Finset.mem_sdiff, Finset.mem_insert]
    have hn (h : u ∈ U) : u ≠ v ∧ u ≠ w :=
      ⟨fun e ↦ hv (e ▸ h), fun e ↦ hw (e ▸ h)⟩
    tauto
  rw [clusterWeight_factor hi hj hK, exterior_sum, he]
  rfl

/-- Equation `bias:eq:markedidentity` for the pinned tensors with any
complex coefficient. The ambient simple torus only requires L ≥ 3. -/
theorem marked_identity_native (r : ℂ) (x : nativeTorusSamples L 2 2)
    (U : Finset TV) (v w : TV) (hvw : v ≠ w) (hv : v ∉ U) (hw : w ∉ U) :
    2 * (gap (pinnedNorm r x) U v w : ℂ) =
      ∑ B ∈ U.powerset, markedTerm r x v w B * (pinnedNorm r x (U \ B) : ℂ) ^ 2 := by
  rw [gap_cluster_sum r x U v w hvw hv hw]
  exact Finset.sum_congr rfl fun B hB ↦ marked_cluster r x U v w hv hw B
    (Finset.mem_powerset.mp hB)

theorem markedIdentity : MarkedIdentity := by
  intro m _ _ _ _
  exact marked_identity_native

theorem partial_expansion : PartialSpin.model.Expansion := by
  exact partial_expansion_of_marked_square markedIdentity.square

theorem partial_wick_estimate : WickEstimate PartialSpin.model.rootCost := by
  exact PartialSpin.model.wickEstimate partial_expansion PartialSpin.rows

/-- Both remaining hypotheses are purely planar counting statements. -/
theorem fixed_bias_of_two_counts (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_marked_identity markedIdentity ha ht

end PEPSProofs.BiasConstant
