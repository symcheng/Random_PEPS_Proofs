import PEPSProofs.AmplitudeFinitePowersResample

/-! Uniform inverse half moments along any sequence of fresh sites. -/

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
variable [NeZero D]

def invHalf (O B : Finset V) (x : gaussianGraphSamples G D 1) :=
  Real.sqrt (partition O x / partition B x)

omit [NeZero D] in
theorem invHalf_measurable (O B : Finset V) :
    Measurable (invHalf O B : gaussianGraphSamples G D 1 → ℝ) := by
  exact Real.continuous_sqrt.measurable.comp
    ((measurable_gaussianGraph_partialContraction O).div
      (measurable_gaussianGraph_partialContraction B))

theorem invHalf_split (hv : v ∉ B) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    invHalf B (insert v B) ((gaussianGraphSplit G D 1 v).symm (r, a)) =
      gaussianProbeTrace (outsideCavity B v r) a ^ (-(1 / 2) : ℝ) := by
  have he : partition (insert v B) ((gaussianGraphSplit G D 1 v).symm (r, a)) /
      partition B ((gaussianGraphSplit G D 1 v).symm (r, a)) =
      gaussianProbeTrace (outsideCavity B v r) a :=
    gaussianGraph_readout_split_fresh B v hv (NeZero.ne D) r a
  rw [← he, invHalf, ← inv_div, Real.sqrt_inv, Real.sqrt_eq_rpow, partition, partition,
    Real.rpow_neg (div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _))]

theorem invHalf_step (hv : v ∉ B) (ho : O ⊆ B) :
    let ν := gaussianGraphSiteLaw G D 1 v
    let e := gaussianGraphSplit G D 1 v
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v,
      Integrable (fun a ↦ invHalf O (insert v B) (e.symm (r, a))) ν ∧
      (∫ a, invHalf O (insert v B) (e.symm (r, a)) ∂ν) ≤
        invHalf O B (e.symm (r, 0)) * Real.Gamma (1 / 2) := by
  intro ν e
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have hp := hs.quasiMeasurePreserving.ae (partition_positive (G := G) (D := D) B)
  filter_upwards [Measure.ae_ae_of_ae_prod hp, outside_state (G := G) (NeZero.ne D) v B]
    with r hr ht
  let c := invHalf O B (e.symm (r, 0))
  have he : ∀ᵐ a ∂ν, invHalf O (insert v B) (e.symm (r, a)) = c *
      gaussianProbeTrace (outsideCavity B v r) a ^ (-(1 / 2) : ℝ) := by
    filter_upwards [hr] with a ha
    have hu : 0 < partition B (e.symm (r, a)) := ha
    have hc : c = invHalf O B (e.symm (r, a)) := by
      unfold c invHalf e
      rw [partition_fresh hv r a, partition_fresh (Finset.notMem_mono ho hv) r a]
    rw [hc, ← invHalf_split hv, invHalf, invHalf, invHalf, ← Real.sqrt_mul
      (div_nonneg (show 0 ≤ partition O (e.symm (r, a)) from
        partialContraction_nonneg _ _) hu.le)]
    congr 1
    exact (div_mul_div_cancel₀ hu.ne').symm
  obtain ⟨hi, hb⟩ := probe_half (gaussianGraphCavityState_posSemidef _ _ _) ht.1
  refine ⟨(hi.const_mul c).congr (EventuallyEq.symm he), ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

theorem invHalf_insert (hv : v ∉ B) (ho : O ⊆ B)
    (hi : Integrable (invHalf O B) (gaussianGraphLaw G D 1)) :
    let μ := gaussianGraphLaw G D 1
    Integrable (invHalf O (insert v B)) μ ∧
      (∫ x, invHalf O (insert v B) x ∂μ) ≤ (∫ x, invHalf O B x ∂μ) * Real.Gamma (1 / 2) := by
  intro μ
  let ρ := gaussianGraphOutsideLaw G D 1 v
  let ν := gaussianGraphSiteLaw G D 1 v
  let e := gaussianGraphSplit G D 1 v
  let f := fun r ↦ invHalf O B (e.symm (r, 0))
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have he : (invHalf O B) ∘ e.symm = fun z ↦ f z.1 := by
    funext z
    simp only [Function.comp_apply, f, invHalf, e]
    rw [partition_fresh hv z.1 z.2, partition_fresh (Finset.notMem_mono ho hv) z.1 z.2]
  have hh := hs.integrable_comp_of_integrable hi
  rw [he] at hh
  have hf : Integrable f ρ := hh.of_comp_fst (NeZero.ne ν)
  have h := integral_fresh_site_bound ρ ν (error := (invHalf O (insert v B)) ∘ e.symm)
    (((invHalf_measurable _ _).comp e.symm.measurable).aestronglyMeasurable)
    (fun _ ↦ Real.sqrt_nonneg _) (hf.mul_const (Real.Gamma (1 / 2))) (invHalf_step hv ho)
  refine ⟨(hs.integrable_comp_emb e.symm.measurableEmbedding).mp h.1, ?_⟩
  rw [← hs.integral_comp' (invHalf O (insert v B)), ← hs.integral_comp' (invHalf O B)]
  refine h.2.trans_eq ?_
  change (∫ r, f r * Real.Gamma (1 / 2) ∂ρ) = (∫ z, (invHalf O B ∘ e.symm) z ∂ρ.prod ν) * _
  rw [he, integral_fun_fst, probReal_univ, one_smul, integral_mul_const]

def halfCost := 1 + Real.Gamma (1 / 2)

theorem one_le_halfCost : 1 ≤ halfCost :=
  le_add_of_nonneg_right (Real.Gamma_pos_of_pos (by norm_num)).le

theorem inverse_patch (hd : Disjoint O S) :
    let μ := gaussianGraphLaw G D 1
    Integrable (invHalf O (O ∪ S)) μ ∧
      (∫ x, invHalf O (O ∪ S) x ∂μ) ≤ halfCost ^ S.card := by
  intro μ
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty, Finset.card_empty, pow_zero]
    have he : invHalf O O =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [partition_positive O] with x hx
      rw [invHalf, div_self hx.ne', Real.sqrt_one]
    exact ⟨(integrable_const _).congr he.symm, by rw [integral_congr_ae he]; simp⟩
  | @insert v S hv ih =>
    obtain ⟨hi, hu⟩ := ih (hd.mono_right (Finset.subset_insert _ _))
    have hn : v ∉ O ∪ S := fun h ↦ (Finset.mem_union.mp h).elim
      (Finset.disjoint_right.mp hd (Finset.mem_insert_self _ _)) hv
    rw [Finset.union_insert, Finset.card_insert_of_notMem hv, pow_succ]
    obtain ⟨hj, ht⟩ := invHalf_insert hn Finset.subset_union_left hi
    exact ⟨hj, ht.trans (mul_le_mul hu (le_add_of_nonneg_left zero_le_one)
      (Real.Gamma_pos_of_pos (by norm_num)).le
      (pow_nonneg (zero_le_one.trans one_le_halfCost) _))⟩

end PEPSProofs.AmplitudeFinitePowers
