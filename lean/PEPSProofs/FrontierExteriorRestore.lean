import PEPSProofs.FrontierExteriorTrace
import PEPSProofs.FrontierGaussianReadout

/-! Restore deterministically omitted exterior sites around a fixed support. -/

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p n : ℕ}

set_option maxHeartbeats 600000 in
theorem Cut.measurable_numberedBoundaryState (c : Cut G) (order : Fin n ≃ c.selected) (U : Finset V) :
    Measurable (fun x : gaussianGraphSamples G 5 p ↦ c.numberedBoundaryState order (gaussianGraphRows x) U) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  let e := c.numberedBoundaryIndex order
  exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp
    (c.measurable_gaussianSelectedState (D := 5) (p := p) U))

noncomputable def Cut.exteriorDistance (c : Cut G) (order : Fin n ≃ c.selected) (U U' : Finset V)
    (x : gaussianGraphSamples G 5 p) : ℝ :=
  Matrix.traceNorm (c.numberedBoundaryState order (gaussianGraphRows x) U' -
    c.numberedBoundaryState order (gaussianGraphRows x) U)

set_option maxHeartbeats 800000 in
theorem Cut.measurable_numberedBoundarySub (c : Cut G) (order : Fin n ≃ c.selected) (U U' : Finset V) :
    Measurable (fun x : gaussianGraphSamples G 5 p ↦
      c.numberedBoundaryState order (gaussianGraphRows x) U' -
        c.numberedBoundaryState order (gaussianGraphRows x) U) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have entry (S : Finset V) : Measurable (fun x : gaussianGraphSamples G 5 p ↦
      c.numberedBoundaryState order (gaussianGraphRows x) S i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (c.measurable_numberedBoundaryState order S))
  exact (entry U').sub (entry U)

theorem Cut.integrable_exteriorDistance (hp : 1 < p) (c : Cut G) (order : Fin n ≃ c.selected)
    (U U' : Finset V) : Integrable (c.exteriorDistance order U U') (gaussianGraphLaw G 5 p) := by
  have hpos (S : Finset V) : ∀ᵐ x ∂gaussianGraphLaw G 5 p,
      (c.numberedBoundaryState order (gaussianGraphRows x) S).PosSemidef ∧
        (c.numberedBoundaryState order (gaussianGraphRows x) S).trace = 1 := by
    filter_upwards [Cut.gaussianCut_trace_ne_zero_ae (G := G) (D := 5) (by decide) hp] with x hx
    let e := c.numberedBoundaryIndex order
    exact ⟨(c.selectedState_posSemidef _ _).submatrix e,
      (Matrix.trace_submatrix_equiv e _).trans (c.selectedState_trace _ _ (hx c S))⟩
  exact integrable_continuous_density_sub _ (continuous_traceNorm _) _ _
    (c.measurable_numberedBoundarySub order U U') (hpos U) (hpos U')

/-- A single activation farther than `t` from the projected support has a
uniform mean exterior trace-distance bound. -/
theorem exteriorDistance_single_of_localSectorBounds (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (X : Finset V) {m : ℕ} (hm : X.card ≤ m) (order : Fin n ≃ (exteriorCut G X).selected)
    (U : Finset V) (w : V) (t : ℕ) (hfar : ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (hlocal : Cut.LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) U (insert w U))) :
    (∫ x, (exteriorCut G X).exteriorDistance order U (insert w U) x ∂gaussianGraphLaw G 5 p) ≤
      2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (5 ^ n) → Fin (5 ^ n) → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin (5 ^ n)) (Fin (5 ^ n)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (5 ^ n) → Fin (5 ^ n) → ℂ))
  exact mean_trace_fixed_exterior_actual (gaussianGraphLaw G 5 p) hdegree w X hm order gaussianGraphRows
    U (insert w U) t hfar ((exteriorCut G X).measurable_numberedBoundarySub order U (insert w U)).aestronglyMeasurable
    (fun d ↦ d.integrable_observedErrorAt hp U (insert w U)) hlocal

/-- Restore all omitted exterior sites. Their distance to the fixed support
stays the same across the chain of retained profiles. -/
theorem exteriorDistance_restore (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (X : Finset V) {m : ℕ} (hm : X.card ≤ m) (order : Fin n ≃ (exteriorCut G X).selected)
    (U W : Finset V) (t : ℕ)
    (hfar : ∀ w ∈ W, ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (hlocal : ∀ (S : Finset V) (w : V), w ∈ W → w ∉ S →
      Cut.LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) S (insert w S))) :
    (∫ x, (exteriorCut G X).exteriorDistance order U (U ∪ W) x ∂gaussianGraphLaw G 5 p) ≤
      W.card * (2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100)) := by
  classical
  let c := exteriorCut G X
  let μ := gaussianGraphLaw G 5 p
  let Q := 2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have htriangle (A B C : Finset V) (x : gaussianGraphSamples G 5 p) :
      c.exteriorDistance order A C x ≤ c.exteriorDistance order A B x + c.exteriorDistance order B C x := by
    let R := fun S ↦ c.numberedBoundaryState order (gaussianGraphRows x) S
    change Matrix.traceNorm (R C - R A) ≤ Matrix.traceNorm (R B - R A) + Matrix.traceNorm (R C - R B)
    rw [show R C - R A = (R B - R A) + (R C - R B) by abel]
    exact Matrix.traceNorm_add_le _ _
  change (∫ x, c.exteriorDistance order U (U ∪ W) x ∂μ) ≤ W.card * Q
  induction W using Finset.induction_on with
  | empty => simp [Cut.exteriorDistance]
  | @insert w W hw ih =>
    have hprev := ih (fun v hv ↦ hfar v (Finset.mem_insert_of_mem hv))
      (fun S v hv ↦ hlocal S v (Finset.mem_insert_of_mem hv))
    have hstep : (∫ x, c.exteriorDistance order (U ∪ W) (insert w (U ∪ W)) x ∂μ) ≤ Q := by
      by_cases hwS : w ∈ U ∪ W
      · simpa [Cut.exteriorDistance, Finset.insert_eq_of_mem hwS] using hQ
      · exact exteriorDistance_single_of_localSectorBounds hp hdegree X hm order _ w t
          (hfar w (Finset.mem_insert_self _ _)) (hlocal _ _ (Finset.mem_insert_self _ _) hwS)
    rw [Finset.union_insert, Finset.card_insert_of_notMem hw, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 := c.integrable_exteriorDistance hp order U (U ∪ W)
    have h2 := c.integrable_exteriorDistance hp order (U ∪ W) (insert w (U ∪ W))
    have h3 := c.integrable_exteriorDistance hp order U (insert w (U ∪ W))
    refine (integral_mono h3 (h1.add h2) (htriangle _ _ _)).trans ?_
    change (∫ x, c.exteriorDistance order U (U ∪ W) x +
      c.exteriorDistance order (U ∪ W) (insert w (U ∪ W)) x ∂μ) ≤ _
    rw [integral_add h1 h2]
    exact add_le_add hprev hstep

end PEPSProofs.FrontierFive
