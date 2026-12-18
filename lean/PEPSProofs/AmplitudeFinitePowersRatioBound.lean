import PEPSProofs.AmplitudeFinitePowersRatioMetric
import PEPSProofs.AmplitudeFinitePowersSquareBarrier

/-! Original-law comparison of the actual insertion ratios. All estimates are uniform in the exterior volume. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}
variable {P S B I : Finset V} {v : V} {k : ℕ}

def ratioChange (O P S : Finset V) (v : V) (x : gaussianGraphSamples G D 1) :=
  discrepancy (partition (O ∪ S) x / partition (O ∪ S.erase v) x)
    (partition (P ∪ S) x / partition (P ∪ S.erase v) x)

theorem ratioChange_measurable (O P S : Finset V) (v : V) :
    Measurable (ratioChange O P S v : gaussianGraphSamples G D 1 → ℝ) := by
  have hm := measurable_gaussianGraph_partialContraction (G := G) (D := D) (p := 1)
  have hu := (hm (O ∪ S)).div (hm (O ∪ S.erase v))
  have hv := (hm (P ∪ S)).div (hm (P ∪ S.erase v))
  exact (continuous_abs.measurable.comp (hu.sub hv)).div (hu.add hv)

theorem ratioChange_point [NeZero D] (O P S : Finset V) (v : V) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂gaussianGraphLaw G D 1, 0 ≤ ratioChange O P S v x ∧
      ratioChange O P S v x ≤ |scaledDet O P S v x| / t ^ 4 +
        t * (invHalf O (O ∪ S) x + invHalf P (P ∪ S.erase v) x) := by
  filter_upwards [partition_positive (O ∪ S), partition_positive (O ∪ S.erase v),
    partition_positive (P ∪ S), partition_positive (P ∪ S.erase v),
    partition_positive O, partition_positive P] with x ha hb hc hd hu hw
  exact ⟨(discrepancy_range (div_pos ha hb) (div_pos hc hd)).1,
    discrepancy_bound ha hb hc hd hu hw ht⟩

def boxCost (n : ℕ) := (4 : ℝ) ^ n + (halfCost ^ n + halfCost ^ n)

theorem boxCost_mono : Monotone boxCost := by
  intro i j h
  have hh := pow_le_pow_right₀ one_le_halfCost h
  exact add_le_add (pow_le_pow_right₀ (by norm_num) h) (add_le_add hh hh)

theorem LocalBarrier.ratio_mean [NeZero D] (h : LocalBarrier G O S v (2 * (5 * k)))
    (hp : P ⊆ O) (hd : Disjoint O S) :
    let μ := gaussianGraphLaw G D 1
    Integrable (ratioChange O P S v) μ ∧
      (∫ x, ratioChange O P S v x ∂μ) ≤ boxCost S.card * (D : ℝ)⁻¹ ^ k := by
  intro μ
  let t := (D : ℝ)⁻¹ ^ k
  have ht : 0 < t := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))) _
  obtain ⟨ha, ha'⟩ := h.scaled_mean (D := D) hp hd
  obtain ⟨hb, hb'⟩ := inverse_patch (G := G) (D := D) hd
  obtain ⟨hc, hc'⟩ := inverse_patch (G := G) (D := D) (hd.mono hp (Finset.erase_subset v S))
  have hi := (ha.abs.div_const (t ^ 4)).add ((hb.add hc).const_mul t)
  have hu := ratioChange_point (G := G) (D := D) O P S v ht
  have hj : Integrable (ratioChange O P S v) μ := by
    refine hi.mono' (ratioChange_measurable _ _ _ _).aestronglyMeasurable ?_
    filter_upwards [hu] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  refine ⟨hj, (integral_mono_ae hj hi (hu.mono fun _ hx ↦ hx.2)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (ha.abs.div_const _) (show Integrable (fun x ↦ t * (invHalf O (O ∪ S) x +
    invHalf P (P ∪ S.erase v) x)) μ from (hb.add hc).const_mul t), integral_div,
    integral_const_mul, integral_add hb hc]
  refine (add_le_add (div_le_div_of_nonneg_right ha' (pow_nonneg ht.le 4))
    (mul_le_mul_of_nonneg_left (add_le_add hb' (hc'.trans
      (pow_le_pow_right₀ one_le_halfCost Finset.card_erase_le))) ht.le)).trans_eq ?_
  rw [Nat.mul_comm 5, pow_mul]
  change 4 ^ S.card * t ^ 5 / t ^ 4 + t * _ = boxCost S.card * t
  unfold boxCost
  field_simp

def readRatio (U : Finset V) (r : V) (x : gaussianGraphSamples G D 1) :=
  partition (insert r U) x / partition U x

def readChange (U : Finset V) (r v : V) (x : gaussianGraphSamples G D 1) :=
  discrepancy (readRatio U r x) (readRatio (U.erase v) r x)

theorem readChange_eq [NeZero D] (U W : Finset V) (r : V) (hv : v ∈ W) :
    readChange U r v =ᵐ[gaussianGraphLaw G D 1]
      ratioChange (insert r (U \ W)) (U \ W) (U ∩ W) v := by
  have hu : U \ W ∪ (U ∩ W) = U := by ext; simp; tauto
  have he : U \ W ∪ (U ∩ W).erase v = U.erase v := by
    ext a
    by_cases h : a = v
    · simp [h, hv]
    · simp [h]; tauto
  filter_upwards [partition_positive U, partition_positive (U.erase v),
    partition_positive (insert r (U.erase v))] with x ha hb hc
  rw [readChange, readRatio, readRatio, ratioChange, Finset.insert_union, Finset.insert_union,
    hu, he, discrepancy_cross ha hb, discrepancy_cross hc hb, mul_comm (partition U x)]

open TNLean.PEPS (TorusVertex torusGraph)

def windowSize (k : ℕ) := (2 * (2 * (5 * k)) + 1) ^ 2

/-- Deleting a site next to a large connected inactive set affects a distant
readout by at most Cₖ D⁻ᵏ in expected relative discrepancy. -/
theorem distant_readout {L : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
    {T U : Finset (TorusVertex L L)} {r v w : TorusVertex L L}
    (ht : ((torusGraph L L).induce (T : Set (TorusVertex L L))).Connected)
    (hl : windowSize k < T.card) (hd : Disjoint T U) (hw : w ∈ T)
    (ha : (torusGraph L L).Adj v w) (hr : v ∉ squareWindow (2 * (5 * k)) r) :
    let μ := gaussianGraphLaw (torusGraph L L) D 1
    Integrable (readChange U r v) μ ∧
      (∫ x, readChange U r v x ∂μ) ≤ boxCost (windowSize k) * (D : ℝ)⁻¹ ^ k := by
  intro μ
  let W := squareWindow (2 * (5 * k)) v
  have hk := side_of_chain (k := 2 * (5 * k)) hl
  have hv : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (level_origin hk v).le.trans
    (Nat.zero_le _)⟩
  have ho : Disjoint (insert r (U \ W)) W := by
    refine Finset.disjoint_left.mpr fun a h h' ↦ ?_
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hr (window_reverse hk h')
    · exact (Finset.mem_sdiff.mp h).2 h'
  have hb := chain_barrier ho (hd.mono_right (Finset.inter_subset_left (s₂ := W))) ht hl hw ha
  obtain ⟨hi, he⟩ := hb.ratio_mean (D := D) (Finset.subset_insert _ _)
    (ho.mono_right Finset.inter_subset_right)
  have hc := readChange_eq (G := torusGraph L L) (D := D) U W r hv
  refine ⟨hi.congr hc.symm, (integral_congr_ae hc).trans_le (he.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (boxCost_mono (Finset.card_le_card Finset.inter_subset_right |>.trans (window_card _ _)))
    (by positivity)

end PEPSProofs.AmplitudeFinitePowers
