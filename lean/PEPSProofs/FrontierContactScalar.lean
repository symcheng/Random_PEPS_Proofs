import PEPSProofs.FrontierContactHaar
import PEPSProofs.FrontierContactScalarConditional
import PEPSProofs.FrontierContactScalarMass
import PEPSProofs.FrontierContactFactor

/-! The scalar normalization contribution to the actual frontier recurrence. -/

open MeasureTheory
open scoped Matrix BigOperators ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

open FrontierHaar

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem measurable_difference_ratio_trace {Ω N : Type*} [MeasurableSpace Ω] [Fintype N]
    (T R : Ω → Matrix N N ℂ) (hT : Measurable T) (hR : Measurable R) :
    Measurable (fun z => Complex.normSq (((T z).trace - (R z).trace) / (T z).trace)) := by
  have hU := continuous_id.matrix_trace.measurable.comp hR
  have hU' := continuous_id.matrix_trace.measurable.comp hT
  exact Complex.continuous_normSq.measurable.comp ((hU'.sub hU).div hU')

private theorem contactScalarWeight_measurable (c : Cut G) (x : V) (hx : x ∉ c.removed) (U U' : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p => c.contactScalarWeight x hx z U U') :=
  measurable_difference_ratio_trace _ _ (c.measurable_contactLocalOutput (D := D) (p := p) x hx U')
    (c.measurable_contactLocalOutput (D := D) (p := p) x hx U)

private theorem contactOutputTrace_rotateSeries (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hRoot : x ∈ U)
    (as : c.EndpointOperations c.selectedEndpoints D p) (z : gaussianGraphSamples G D p) :
    (c.contactLocalOutput x hx (gaussianGraphRows (c.rotateGraphSeries c.selectedEndpoints as z)) U).trace =
      (c.contactLocalOutput x hx (gaussianGraphRows z) U).trace := by
  let d := c.fullDeletion x
  have hTr := c.cutTraces_rotateSeries d x hx (by rfl) U c.selectedEndpoints hS as z
  dsimp only at hTr
  simp only [contactLocalOutput, c.contactOutput_trace_eq_cutGram_div x hx _ U hRoot]
  exact congrArg₂ (· / ·) hTr.1 hTr.2

/-- Both the scalar difference and its denominator stay fixed under every
parent endpoint rotation, including the root rotation. -/
theorem contactScalarWeight_rotateSeries (c : Cut G) (x : V) (hx : x ∉ c.removed) (U U' : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hS' : c.selectedEndpoints ⊆ U') (hRoot : x ∈ c.selectedEndpoints)
    (as : c.EndpointOperations c.selectedEndpoints D p) (z : gaussianGraphSamples G D p) :
    c.contactScalarWeight x hx (c.rotateGraphSeries c.selectedEndpoints as z) U U' =
      c.contactScalarWeight x hx z U U' := by
  simp only [contactScalarWeight, c.contactOutputTrace_rotateSeries (D := D) x hx U hS (hS hRoot) as z,
    c.contactOutputTrace_rotateSeries (D := D) x hx U' hS' (hS' hRoot) as z]

private theorem scalarChargeAt_factor (p : ℝ) (s t : ℕ) (hk : 2 < allRows p s t) :
    let k := allRows p s t
    haarAt p s t * ((k + 2) / ((k - 1) * (k - 2))) = scalarChargeAt p s t := by
  dsimp only [scalarChargeAt, inverseSecondAt]
  have hk₀ : allRows p s t ≠ 0 := by linarith
  have hk₁ : allRows p s t - 1 ≠ 0 := by linarith
  have hk₂ : allRows p s t - 2 ≠ 0 := by linarith
  field_simp

set_option maxHeartbeats 900000 in
private theorem contactScalarWeight_le_children (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V) :
    let μ := gaussianGraphLaw G 5 p
    let k := allRows p (c.profile x).1 (c.profile x).2
    let R := c.childErrors x (c.scalarChoices x) false (fun d => d.observedErrorMean (p := p) U U')
    let weight := fun z : gaussianGraphSamples G 5 p => c.contactScalarWeight x hx z U U'
    Integrable weight μ ∧ (∫ z, weight z ∂μ) ≤ (k + 2) / ((k - 1) * (k - 2)) * R := by
  intro μ k R weight
  let o := (c.profile x).1
  let t := (c.profile x).2
  let n := p * 5 ^ t * 5 ^ o
  let mass := fun z : gaussianGraphSamples G 5 p => gaussianScalarMass
    (c.contactInput x hx (gaussianGraphRows z) U') (c.contactInput x hx (gaussianGraphRows z) U)
  let original := fun z : gaussianGraphSamples G 5 p => c.contactScalarMass x hx (gaussianGraphRows z) U U'
  have hMass : original =ᵐ[μ] mass := ae_of_all μ fun z => by
    unfold original mass gaussianScalarMass
    rewrite [c.contactScalarMass_eq_pairSum (p := p) x hx (gaussianGraphRows z) U U']
    apply Finset.sum_congr (by ext; simp)
    intro j _
    apply congrArg Complex.normSq
    simp only [Matrix.partialTraceRight_apply]
  have hSource : Integrable original μ ∧ (∫ z, original z ∂μ) = R :=
    c.integral_contactScalarMass_eq_childErrors (p := p) x hx hp U U'
  have hMassInt : Integrable mass μ := hSource.1.congr hMass
  have hM : (∫ z, mass z ∂μ) = R := (integral_congr_ae hMass).symm.trans hSource.2
  have hCond : Integrable weight μ ∧ (∫ z, weight z ∂μ) ≤
      ((n : ℝ) + 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * ∫ z, mass z ∂μ :=
    c.integral_contactScalarWeight_le (p := p) x hx hp ho U U' hMassInt
  have hkCast : (n : ℝ) = k := by simp [n, k, o, t, allRows, bathRows]
  simpa only [hkCast, hM] using hCond

set_option maxHeartbeats 900000 in
private theorem contactScalarWeight_le_childrenAt [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V) :
    let μ := gaussianGraphLaw G D p
    let k := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    let R := ∑ J ∈ c.scalarChoices x,
      (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J false).gaussianErrorMean (D := D) (p := p) U U'
    let weight := fun z : gaussianGraphSamples G D p => c.contactScalarWeight x hx z U U'
    Integrable weight μ ∧ (∫ z, weight z ∂μ) ≤ (k + 2) / ((k - 1) * (k - 2)) * R := by
  intro μ k R weight
  let mass := fun z : gaussianGraphSamples G D p => gaussianScalarMass
    (c.contactInput x hx (gaussianGraphRows z) U') (c.contactInput x hx (gaussianGraphRows z) U)
  let original := fun z : gaussianGraphSamples G D p => c.contactScalarMass x hx (gaussianGraphRows z) U U'
  have hMass : original =ᵐ[μ] mass := ae_of_all μ fun z => by
    unfold original mass gaussianScalarMass
    rewrite [c.contactScalarMass_eq_pairSum (p := p) x hx (gaussianGraphRows z) U U']
    apply Finset.sum_congr (by ext; simp)
    intro j _
    apply congrArg Complex.normSq
    simp only [Matrix.partialTraceRight_apply]
  have hSource : Integrable original μ ∧ (∫ z, original z ∂μ) = R :=
    c.integral_contactScalarMass_eq_scalarChoices (D := D) (p := p) x hx hp U U'
  have hMassInt : Integrable mass μ := hSource.1.congr hMass
  have hM : (∫ z, mass z ∂μ) = R := (integral_congr_ae hMass).symm.trans hSource.2
  have hCond : Integrable weight μ ∧ (∫ z, weight z ∂μ) ≤
      ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) * ∫ z, mass z ∂μ :=
    c.integral_contactScalarWeight_le_at (D := D) (p := p) hD x hx hp ho U U' hMassInt
  simpa only [hM] using hCond

set_option maxHeartbeats 1700000 in
/-- The actual same-sample B term is integrable and bounded by the exact
scalar charge, the spectator Haar factors, and the fresh-only children. -/
theorem integral_actual_contact_scalar_charge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hS' : c.selectedEndpoints ⊆ U') :
    let μ := gaussianGraphLaw G 5 p
    Integrable (fun z => c.contactScalarEnergy x hx z U U') μ ∧
      (∫ z, c.contactScalarEnergy x hx z U U' ∂μ) ≤ scalarChargeAt p (c.profile x).1 (c.profile x).2 *
        (c.spectatorWeight x : ℝ) * (c.spectatorHaarProduct x : ℝ) *
          c.childErrors x (c.scalarChoices x) false (fun d => d.observedErrorMean (p := p) U U') := by
  classical
  intro μ
  let o := (c.profile x).1
  let t := (c.profile x).2
  let h₂ : 2 ≤ p := hp
  let F := boundaryFactor (c.cutHaarList p h₂)
  let f := haarAt p o t
  let k := allRows p o t
  let C := (k + 2) / ((k - 1) * (k - 2))
  let H := (c.spectatorWeight x : ℝ) * (c.spectatorHaarProduct x : ℝ)
  let R := c.childErrors x (c.scalarChoices x) false (fun d => d.observedErrorMean (p := p) U U')
  let weight := fun z : gaussianGraphSamples G 5 p => c.contactScalarWeight x hx z U U'
  obtain ⟨hIntW, hCond⟩ := c.contactScalarWeight_le_children (p := p) x hx hp ho U U'
  have hRoot : x ∈ c.selectedEndpoints := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp ho
    exact (c.mem_selectedEndpoints x).mpr ⟨v, mem_selectedAt.mp hv⟩
  have hNonneg (z : gaussianGraphSamples G 5 p) : 0 ≤ weight z := Complex.normSq_nonneg _
  obtain ⟨hIntE, hHaar⟩ := c.weighted_observedProfileEnergy_le p h₂ U hS weight
    (c.contactScalarWeight_measurable (D := 5) (p := p) x hx U U') hNonneg hIntW
    (c.contactScalarWeight_rotateSeries (D := 5) (p := p) x hx U U' hS hS' hRoot)
  refine ⟨hIntE, ?_⟩
  have hF : F ≤ f * H := c.cutHaarList_factor_le_root_spectators p h₂ x ho
  have hk : 2 < k := by
    have hkCast : ((p * 5 ^ t * 5 ^ o : ℕ) : ℝ) = k := by simp [k, allRows, bathRows]
    rw [← hkCast]
    exact_mod_cast (show 2 < p * 5 ^ t * 5 ^ o by
      have ha : p ≤ p * 5 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
      have hb : 5 ≤ 5 ^ o := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (Nat.succ_le_of_lt ho)
      exact (by decide : 2 < 2 * 5).trans_le (Nat.mul_le_mul ((Nat.succ_le_of_lt hp).trans ha) hb))
  have hCharge : f * C = scalarChargeAt p o t := scalarChargeAt_factor p o t hk
  calc
    _ ≤ F * ∫ z, weight z ∂μ := hHaar
    _ ≤ (f * H) * (C * R) := mul_le_mul hF hCond (integral_nonneg hNonneg)
      ((boundaryFactor_nonneg _).trans hF)
    _ = (f * C) * (H * R) := mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [hCharge]
      simp only [H, mul_assoc, o, t, R]

private theorem uniform_scalarCharge_factor {D p o c : ℕ} (hk : 2 < p * D ^ c * D ^ o) :
    let k : ℝ := (p : ℝ) * (D : ℝ) ^ c * (D : ℝ) ^ o
    (UniformFrontier.haar D p o c : ℝ) * ((k + 2) / ((k - 1) * (k - 2))) =
      (UniformFrontier.scalarCharge D p o c : ℝ) := by
  intro k
  have h : 2 < k := by
    dsimp only [k]
    exact_mod_cast hk
  have hk₀ : k ≠ 0 := by linarith
  have hk₁ : k - 1 ≠ 0 := by linarith
  have hk₂ : k - 2 ≠ 0 := by linarith
  simp only [UniformFrontier.scalarCharge, UniformFrontier.allRows, UniformFrontier.bathRows,
    inverseSecond, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub,
    Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  change _ = (k ^ 2 / ((k - 1) * (k - 2))) * (1 + 2 / k) *
    (UniformFrontier.haar D p o c : ℝ) / k
  field_simp

set_option maxHeartbeats 1700000 in
/-- The same-sample scalar contribution is bounded by the exact root
charge, the actual spectator Haar factors, and the fresh-only child energies. -/
theorem integral_actual_contact_scalar_charge_at [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hS' : c.selectedEndpoints ⊆ U') :
    let μ := gaussianGraphLaw G D p
    Integrable (fun z => c.contactScalarEnergy x hx z U U') μ ∧
      (∫ z, c.contactScalarEnergy x hx z U U' ∂μ) ≤
        (UniformFrontier.scalarCharge D p (c.profile x).1 (c.profile x).2 : ℝ) *
        (∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)) *
        ∑ J ∈ c.scalarChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
          (c.child x J false).gaussianErrorMean (D := D) (p := p) U U' := by
  classical
  intro μ
  let o := (c.profile x).1
  let t := (c.profile x).2
  let h₂ : 2 ≤ p := hp
  let F := boundaryFactor (c.cutHaarListAt D p h₂)
  let h := (UniformFrontier.haar D p o t : ℝ)
  let k := p * D ^ t * D ^ o
  let C := ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2))
  let H := ∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)
  let R := ∑ J ∈ c.scalarChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
    (c.child x J false).gaussianErrorMean (D := D) (p := p) U U'
  let weight := fun z : gaussianGraphSamples G D p => c.contactScalarWeight x hx z U U'
  obtain ⟨hIntW, hCond⟩ := c.contactScalarWeight_le_childrenAt (D := D) (p := p) hD x hx hp ho U U'
  have hRoot : x ∈ c.selectedEndpoints := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp ho
    exact (c.mem_selectedEndpoints x).mpr ⟨v, mem_selectedAt.mp hv⟩
  have hNonneg (z : gaussianGraphSamples G D p) : 0 ≤ weight z := Complex.normSq_nonneg _
  obtain ⟨hIntE, hHaar⟩ := c.weighted_observedProfileEnergy_leAt (D := D) p h₂ U hS weight
    (c.contactScalarWeight_measurable (D := D) (p := p) x hx U U') hNonneg hIntW
    (c.contactScalarWeight_rotateSeries (D := D) (p := p) x hx U U' hS hS' hRoot)
  refine ⟨hIntE, ?_⟩
  have hF : F = h * H := c.cutHaarList_factor_eq_root_spectatorsAt D p h₂ x ho
  have hk : 2 < k := by
    have hd : 0 < D := NeZero.pos D
    have ha : p ≤ p * D ^ t := Nat.le_mul_of_pos_right _ (by positivity)
    have hb : D ≤ D ^ o := by simpa only [pow_one] using Nat.pow_le_pow_right hd (Nat.succ_le_of_lt ho)
    exact (by decide : 2 < 2 * 2).trans_le (Nat.mul_le_mul (hp.trans_le ha) (hD.trans hb))
  have hCharge : h * C = (UniformFrontier.scalarCharge D p o t : ℝ) := by
    simpa only [h, C, k, Nat.cast_mul, Nat.cast_pow] using uniform_scalarCharge_factor hk
  calc
    _ ≤ F * ∫ z, weight z ∂μ := hHaar
    _ ≤ F * (C * R) := mul_le_mul_of_nonneg_left hCond (boundaryFactor_nonneg _)
    _ = (h * C) * (H * R) := by rw [hF, mul_mul_mul_comm]
    _ = _ := by rw [hCharge, ← mul_assoc]

end

end PEPSProofs.FrontierFive.Cut
