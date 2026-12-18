import PEPSProofs.AmplitudeFinitePowersPinMagnet

/-! Uniform fourth moments and the weighted purity identity for a quotient with a shared exterior. -/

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

def pathRatio (O B : Finset V) (x : gaussianGraphSamples G D 1) :=
  partition B x / partition O x

omit [NeZero D] in
theorem pathRatio_measurable (O B : Finset V) :
    Measurable (pathRatio O B : gaussianGraphSamples G D 1 → ℝ) := by
  exact (measurable_gaussianGraph_partialContraction _).div (measurable_gaussianGraph_partialContraction _)

omit [NeZero D] in
theorem pathRatio_fresh (hv : v ∉ B) (ho : O ⊆ B) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    pathRatio O B ((gaussianGraphSplit G D 1 v).symm (r, a)) =
      pathRatio O B ((gaussianGraphSplit G D 1 v).symm (r, 0)) := by
  rw [pathRatio, partition_fresh hv, partition_fresh (Finset.notMem_mono ho hv)]
  rfl

theorem pathRatio_split (hv : v ∉ B) (ho : O ⊆ B) :
    let e := gaussianGraphSplit G D 1 v
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v, ∀ᵐ a ∂gaussianGraphSiteLaw G D 1 v,
      pathRatio O (insert v B) (e.symm (r, a)) =
        pathRatio O B (e.symm (r, 0)) * gaussianProbeTrace (outsideCavity B v r) a := by
  intro e
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have hp := hs.quasiMeasurePreserving.ae (partition_positive (G := G) (D := D) B)
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with r hr
  filter_upwards [hr] with a ha
  have hu : 0 < partition B (e.symm (r, a)) := ha
  rw [← readRatio_split hv, ← pathRatio_fresh hv ho r a, pathRatio, pathRatio, readRatio, mul_comm]
  exact (div_mul_div_cancel₀ hu.ne').symm

theorem pathRatio_insert (hv : v ∉ B) (ho : O ⊆ B)
    (hi : Integrable (fun x ↦ pathRatio O B x ^ 4) (gaussianGraphLaw G D 1)) :
    let μ := gaussianGraphLaw G D 1
    Integrable (fun x ↦ pathRatio O (insert v B) x ^ 4) μ ∧
      (∫ x, pathRatio O (insert v B) x ^ 4 ∂μ) ≤ (∫ x, pathRatio O B x ^ 4 ∂μ) * 24 := by
  intro μ
  let ρ := gaussianGraphOutsideLaw G D 1 v
  let ν := gaussianGraphSiteLaw G D 1 v
  let e := gaussianGraphSplit G D 1 v
  let f := fun r ↦ pathRatio O B (e.symm (r, 0)) ^ 4
  let F := fun x : gaussianGraphSamples G D 1 ↦ pathRatio O (insert v B) x ^ 4
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have he : (fun x ↦ pathRatio O B x ^ 4) ∘ e.symm = fun z ↦ f z.1 := by
    funext z
    exact congrArg (· ^ 4) (pathRatio_fresh hv ho z.1 z.2)
  have hh := hs.integrable_comp_of_integrable hi
  rw [he] at hh
  have hf : Integrable f ρ := hh.of_comp_fst (NeZero.ne ν)
  have hm : Measurable F := (pathRatio_measurable _ _).pow_const _
  have h := integral_fresh_site_bound ρ ν (error := F ∘ e.symm)
    (hm.comp e.symm.measurable).aestronglyMeasurable
    (fun _ ↦ by simp only [F, Function.comp_apply]; positivity) (hf.mul_const 24) (by
      filter_upwards [pathRatio_split hv ho, outside_state (G := G) (NeZero.ne D) v B] with r hr ht
      obtain ⟨hj, hu⟩ := probe_fourth (gaussianGraphCavityState_posSemidef _ _ _) ht.1
      have hc : (fun a ↦ F (e.symm (r, a))) =ᵐ[ν]
          fun a ↦ f r * gaussianProbeTrace (outsideCavity B v r) a ^ 4 :=
        hr.mono fun a ha ↦ by simp only [F, f, e, ha, mul_pow]
      refine ⟨(hj.const_mul (f r)).congr hc.symm, ?_⟩
      simp only [Function.comp_apply]
      rw [integral_congr_ae hc, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hu (by unfold f; positivity))
  refine ⟨(hs.integrable_comp_emb e.symm.measurableEmbedding).mp h.1, ?_⟩
  rw [← hs.integral_comp' F, ← hs.integral_comp' (fun x ↦ pathRatio O B x ^ 4)]
  refine h.2.trans_eq ?_
  change (∫ r, f r * 24 ∂ρ) = (∫ z, ((fun x ↦ pathRatio O B x ^ 4) ∘ e.symm) z ∂ρ.prod ν) * _
  rw [he, integral_fun_fst, probReal_univ, one_smul, integral_mul_const]

theorem pathRatio_fourth (hd : Disjoint O S) :
    let μ := gaussianGraphLaw G D 1
    Integrable (fun x ↦ pathRatio O (O ∪ S) x ^ 4) μ ∧
      (∫ x, pathRatio O (O ∪ S) x ^ 4 ∂μ) ≤ 24 ^ S.card := by
  intro μ
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty, Finset.card_empty, pow_zero]
    have he : (fun x ↦ pathRatio O O x ^ 4) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [partition_positive O] with x hx
      rw [pathRatio, div_self hx.ne', one_pow]
    exact ⟨(integrable_const _).congr he.symm, by rw [integral_congr_ae he]; simp⟩
  | @insert v S hv ih =>
    obtain ⟨hi, hu⟩ := ih (hd.mono_right (Finset.subset_insert _ _))
    have hn : v ∉ O ∪ S := fun h ↦ (Finset.mem_union.mp h).elim
      (Finset.disjoint_right.mp hd (Finset.mem_insert_self _ _)) hv
    rw [Finset.union_insert, Finset.card_insert_of_notMem hv, pow_succ]
    obtain ⟨hj, ht⟩ := pathRatio_insert hn Finset.subset_union_left hi
    exact ⟨hj, ht.trans (mul_le_mul_of_nonneg_right hu (by norm_num))⟩

theorem pathRatio_second (hd : Disjoint O S) :
    Integrable (fun x ↦ pathRatio O (O ∪ S) x ^ 2) (gaussianGraphLaw G D 1) := by
  have hi := (pathRatio_fourth (G := G) (D := D) hd).1
  refine MemLp.integrable (q := 2) (by norm_num) ?_
  refine (memLp_two_iff_integrable_sq ((pathRatio_measurable O (O ∪ S)).pow_const (2 : ℕ)).aestronglyMeasurable).mpr ?_
  simpa only [← pow_mul, show 2 * 2 = 4 from rfl] using hi

theorem pathRatio_purity (hv : v ∉ B) (ho : O ⊆ B)
    (hi : Integrable (fun x ↦ pathRatio O B x ^ 2) (gaussianGraphLaw G D 1))
    (hj : Integrable (fun x ↦ pathRatio O (insert v B) x ^ 2) (gaussianGraphLaw G D 1)) :
    let μ := gaussianGraphLaw G D 1
    (∫ x, pathRatio O (insert v B) x ^ 2 ∂μ) =
      ∫ x, pathRatio O B x ^ 2 * (1 + cavityP B v x) ∂μ := by
  intro μ
  let e := gaussianGraphSplit G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have split (F : gaussianGraphSamples G D 1 → ℝ) (hF : Integrable F μ) :
      (∫ x, F x ∂μ) = ∫ r, ∫ a, F (e.symm (r, a)) ∂gaussianGraphSiteLaw G D 1 v
        ∂gaussianGraphOutsideLaw G D 1 v :=
    (hs.integral_comp' F).symm.trans
      (integral_prod (fun z ↦ F (e.symm z)) (hs.integrable_comp_of_integrable hF))
  obtain ⟨hp, hq⟩ := cavityP_split (G := G) (D := D) B v
  have hh : Integrable (fun x ↦ pathRatio O B x ^ 2 * (1 + cavityP B v x)) μ := by
    apply hi.mul_bdd ((integrable_const (1 : ℝ)).add hp).aestronglyMeasurable (c := 2)
    filter_upwards [hq] with x hx
    rw [Pi.add_apply, Real.norm_of_nonneg (by linarith [hx.1] : 0 ≤ 1 + cavityP B v x)]
    linarith [hx.2]
  rw [split _ hj, split _ hh]
  apply integral_congr_ae
  filter_upwards [pathRatio_split hv ho, outside_state (G := G) (NeZero.ne D) v B] with r hr ht
  have he (a : gaussianGraphSiteSample G D 1 v) :
      cavityP B v (e.symm (r, a)) = purity (outsideCavity B v r) :=
    congrArg purity (gaussianGraphCavityState_split_fresh B v r a)
  have hc := hr.mono fun _ h ↦ congrArg (fun t : ℝ ↦ t ^ 2) h
  rw [integral_congr_ae hc]
  simp only [mul_pow, he, e, pathRatio_fresh hv ho r, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  exact congrArg (pathRatio O B (e.symm (r, 0)) ^ 2 * ·)
    (probe_second (gaussianGraphCavityState_posSemidef _ _ _) ht.1)

theorem pathRatio_saving (hv : v ∉ B) (ho : O ⊆ B)
    (hi : Integrable (fun x ↦ pathRatio O B x ^ 2) (gaussianGraphLaw G D 1))
    (hj : Integrable (fun x ↦ pathRatio O (insert v B) x ^ 2) (gaussianGraphLaw G D 1)) :
    let μ := gaussianGraphLaw G D 1
    2 * (∫ x, pathRatio O B x ^ 2 ∂μ) - (∫ x, pathRatio O (insert v B) x ^ 2 ∂μ) =
      ∫ x, pathRatio O B x ^ 2 * (1 - cavityP B v x) ∂μ := by
  intro μ
  obtain ⟨hp, hq⟩ := cavityP_split (G := G) (D := D) B v
  have hi' := hi.mul_bdd hp.aestronglyMeasurable (c := 1) (hq.mono fun _ hx ↦
    (Real.norm_of_nonneg hx.1).le.trans hx.2)
  rw [pathRatio_purity hv ho hi hj]
  simp_rw [mul_add, mul_sub, mul_one]
  rw [integral_add hi hi', integral_sub hi hi']
  ring

end PEPSProofs.AmplitudeFinitePowers
