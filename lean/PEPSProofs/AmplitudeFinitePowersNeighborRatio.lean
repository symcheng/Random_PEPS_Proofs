import PEPSProofs.AmplitudeFinitePowersRatioBound

/-! A fresh site with an inactive neighbor has small relative fluctuations, for arbitrary exterior size. -/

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
variable {r w : V} [NeZero D]

omit [NeZero D] in
theorem readRatio_measurable (U : Finset V) (v : V) :
    Measurable (readRatio U v : gaussianGraphSamples G D 1 → ℝ) :=
  (measurable_gaussianGraph_partialContraction _).div (measurable_gaussianGraph_partialContraction _)

theorem readRatio_pos (U : Finset V) (v : V) :
    ∀ᵐ x ∂gaussianGraphLaw G D 1, 0 < readRatio U v x := by
  filter_upwards [partition_positive (insert v U), partition_positive U] with x hx hu
  exact div_pos hx hu

theorem pinCut_single (hv : v ∉ O) (hw : w ∉ O) (ha : G.Adj v w) :
    1 ≤ (pinCut G O {v}).card := by
  rw [← freeCut_card]
  apply Finset.card_pos.mpr
  refine ⟨Edge.ofAdj ha, ?_⟩
  rcases Edge.ofAdj_endpoints ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [freeCut, h₁, h₂, edgeTouches, ha.ne.symm, hv, hw]

omit [NeZero D] in
theorem single_redraw (hv : v ∉ O) {x : gaussianGraphSamples G D 1} (hx : 0 < partition O x)
    (y : gaussianGraphSamples G D 1) :
    readRatio O v (redraw {v} (x, y)) - 1 =
      fixedCoeff (gaussianGraphRows x) O {v} y / partition O x := by
  have hd : Disjoint O {v} := Finset.disjoint_singleton_right.mpr hv
  have he : filled (gaussianGraphRows x) O ∅ y = partition O x := by
    rw [← partition_redraw hd (Finset.empty_subset _) x y, Finset.union_empty, partition_away hd]
  rw [readRatio, ← Finset.union_singleton, partition_redraw hd (Finset.Subset.refl _),
    partition_away hd, div_sub_one hx.ne']
  rw [fixedCoeff, patchCoeff, show ({v} : Finset V) = insert v ∅ by rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty v)]
  simp [he, sub_eq_add_neg, add_comm]

theorem adjacent_variance (hv : v ∉ O) (hw : w ∉ O) (ha : G.Adj v w) :
    let μ := gaussianGraphLaw G D 1
    Integrable (fun x ↦ (readRatio O v x - 1) ^ 2) μ ∧
      (∫ x, (readRatio O v x - 1) ^ 2 ∂μ) ≤ (D : ℝ)⁻¹ := by
  intro μ
  have hm := ((readRatio_measurable (G := G) (D := D) O v).sub (measurable_const (a := (1 : ℝ)))).pow_const 2
  suffices h : Integrable (fun x ↦ (readRatio O v x - 1) ^ 2) μ ∧
      (∫ x, |(readRatio O v x - 1) ^ 2| ∂μ) ≤ (D : ℝ)⁻¹ by
    simpa only [abs_pow, sq_abs] using h
  refine mean_of_redraw {v} hm ?_
  filter_upwards [partition_positive O] with x hx
  obtain ⟨hi, he⟩ := fixedCoeff_second (gaussianGraphRows x) (Finset.disjoint_singleton_right.mpr hv)
  simp only [Pi.sub_apply, single_redraw hv hx, abs_pow, sq_abs]
  simp only [div_pow]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (pow_pos hx 2)]
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos D)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (pow_le_pow_of_le_one (by positivity) hq (pinCut_single hv hw ha)).trans_eq (pow_one _)

def deviation (O : Finset V) (r : V) (x : gaussianGraphSamples G D 1) :=
  discrepancy (readRatio O r x) 1

omit [NeZero D] in
theorem deviation_measurable (O : Finset V) (r : V) :
    Measurable (deviation O r : gaussianGraphSamples G D 1 → ℝ) := by
  have hm := readRatio_measurable (G := G) (D := D) O r
  exact (continuous_abs.measurable.comp (hm.sub measurable_const)).div (hm.add measurable_const)

theorem deviation_integrable (O : Finset V) (r : V) :
    Integrable (deviation O r) (gaussianGraphLaw G D 1) := by
  refine (integrable_const (1 : ℝ)).mono' (deviation_measurable _ _).aestronglyMeasurable ?_
  filter_upwards [readRatio_pos O r] with x hx
  obtain ⟨hl, hu⟩ := discrepancy_range hx zero_lt_one
  exact (Real.norm_of_nonneg hl).le.trans hu

theorem adjacent_deviation (hv : v ∉ O) (hw : w ∉ O) (ha : G.Adj v w) :
    (∫ x, deviation O v x ∂gaussianGraphLaw G D 1) ≤ Real.sqrt (D : ℝ)⁻¹ := by
  obtain ⟨hi, he⟩ := adjacent_variance (D := D) hv hw ha
  have hh := abs_pair_bound (g := fun _ ↦ (1 : ℝ)) hi (integrable_const _)
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at hh
  refine (integral_mono_ae (deviation_integrable _ _) hh.1 ?_).trans
    (hh.2.trans (Real.sqrt_le_sqrt he))
  filter_upwards [readRatio_pos O v] with x hx
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left hx.le)

theorem change_integrable (U : Finset V) (r v : V) :
    Integrable (readChange U r v) (gaussianGraphLaw G D 1) := by
  have hr := readRatio_measurable (G := G) (D := D) U r
  have hs := readRatio_measurable (G := G) (D := D) (U.erase v) r
  have hm : Measurable (readChange U r v : gaussianGraphSamples G D 1 → ℝ) :=
    (continuous_abs.measurable.comp (hr.sub hs)).div (hr.add hs)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [readRatio_pos U r, readRatio_pos (U.erase v) r] with x ha hb
  obtain ⟨hl, hu⟩ := discrepancy_range ha hb
  exact (Real.norm_of_nonneg hl).le.trans hu

theorem adjacent_change (hv : v ∈ O) (hr : r ∉ O) (hw : w ∉ insert r O) (ha : G.Adj v w) :
    (∫ x, readChange O r v x ∂gaussianGraphLaw G D 1) ≤ 2 * Real.sqrt (D : ℝ)⁻¹ := by
  let U := O.erase v
  have hn : v ∉ U := Finset.notMem_erase _ _
  have hs : v ∉ insert r U :=
    fun h ↦ (Finset.mem_insert.mp h).elim (fun he ↦ hr (he ▸ hv)) hn
  have hw' := Finset.notMem_mono (Finset.insert_subset_insert r (Finset.erase_subset v O)) hw
  have hw'' := Finset.notMem_mono (Finset.subset_insert r U) hw'
  have h₁ := adjacent_deviation (D := D) hs hw' ha
  have h₂ := adjacent_deviation (D := D) hn hw'' ha
  rw [two_mul]
  have hi := deviation_integrable (G := G) (D := D) (insert r U) v
  have hj := deviation_integrable (G := G) (D := D) U v
  refine (integral_mono_ae (change_integrable _ _ _) (hi.add hj) ?_).trans
    ((integral_add hi hj).trans_le (add_le_add h₁ h₂))
  filter_upwards [readRatio_pos (insert r U) v, readRatio_pos U v,
    readChange_eq O {v} r (Finset.mem_singleton_self _)] with x hx hy he
  rw [he]
  have ho : O ∩ {v} = {v} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hv)
  simp only [ratioChange, ho, Finset.sdiff_singleton_eq_erase, Finset.union_singleton,
    Finset.erase_singleton, Finset.union_empty, Pi.add_apply, deviation, readRatio, U]
  rw [discrepancy_symm (partition (insert v (O.erase v)) x / partition (O.erase v) x) 1]
  exact discrepancy_triangle hx zero_lt_one hy

theorem remove_change (O : Finset V) (r v : V) :
    let μ := gaussianGraphLaw G D 1
    (∫ x, deviation O r x ∂μ) ≤
      (∫ x, readChange O r v x ∂μ) + ∫ x, deviation (O.erase v) r x ∂μ := by
  intro μ
  have hi := change_integrable (G := G) (D := D) O r v
  have hj := deviation_integrable (G := G) (D := D) (O.erase v) r
  rw [← integral_add hi hj]
  refine integral_mono_ae (deviation_integrable _ _) (hi.add hj) ?_
  filter_upwards [readRatio_pos O r, readRatio_pos (O.erase v) r] with x ha hb
  exact discrepancy_triangle ha hb zero_lt_one

end PEPSProofs.AmplitudeFinitePowers
