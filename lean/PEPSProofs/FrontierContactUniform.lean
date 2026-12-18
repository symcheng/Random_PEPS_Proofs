import PEPSProofs.FrontierContactWiring
import PEPSProofs.FrontierContactScalar

/-! The two verified local contact terms in the rational form used by the
dimension-uniform deletion recurrence. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem uniform_matrixCharge_eq (D p o c : ℕ) :
    let a := p * D ^ c
    let k := a * D ^ o
    (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ)) =
      (UniformFrontier.matrixCharge D p o c : ℝ) := by
  simp only [UniformFrontier.matrixCharge, UniformFrontier.allRows, UniformFrontier.bathRows,
    inverseSecond, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub,
    Rat.cast_one, Rat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]

set_option maxHeartbeats 900000 in
/-- A common active selected root is deleted in both profiles of the same
Gaussian sample. The matrix choices include the vacuum only when at least
one old spectator leg remains. The scalar choices always omit it. -/
theorem gaussianErrorMean_active_contact_at [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V)
    (hp : 1 < p) (hsel : 0 < (c.profile x).1) (U U' : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (hS' : c.selectedEndpoints ⊆ U') :
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U U'
    let A := (UniformFrontier.matrixCharge D p (c.profile x).1 (c.profile x).2 : ℝ) *
      ∑ J ∈ c.matrixChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J true)
    let B := (UniformFrontier.scalarCharge D p (c.profile x).1 (c.profile x).2 : ℝ) *
      (∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)) *
      ∑ J ∈ c.scalarChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J false)
    E c ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
  intro E A B
  have hx := c.root_not_removed x hsel
  have hRoot : x ∈ c.selectedEndpoints := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hsel
    exact (c.mem_selectedEndpoints x).mpr ⟨v, mem_selectedAt.mp hv⟩
  obtain ⟨hInt, hBound⟩ := c.integral_actual_contact_scalar_charge_at (D := D) (p := p)
    hD x hx hp hsel U U' hS hS'
  have h := c.gaussianErrorMean_active_contact_of_scalar (D := D) hD x hx hp hsel U U'
    (hS hRoot) (hS' hRoot) B hInt hBound
  dsimp only at h
  rw [uniform_matrixCharge_eq D p (c.profile x).1 (c.profile x).2,
    c.all_matrixChild_means_eq_matrixChoices (D := D) x hp U U'] at h
  exact h

set_option maxHeartbeats 900000 in
private theorem gaussianErrorMean_swap (c : Cut G) (U U' : Finset V) :
    c.gaussianErrorMean (D := D) (p := p) U' U = c.gaussianErrorMean (D := D) (p := p) U U' := by
  unfold gaussianErrorMean
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  unfold observedErrorAt
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_mul, Matrix.trace_sub]
  rw [norm_sub_rev]

set_option maxHeartbeats 900000 in
private theorem gaussianErrorMean_active_contact_inactive_spectator [NeZero D] (hD : 2 ≤ D)
    (c : Cut G) (x : V) (hp : 1 < p) (hsel : 0 < (c.profile x).1) (U U' : Finset V)
    (hxU : x ∈ U) (hxU' : x ∈ U') (hS : ¬ c.selectedEndpoints ⊆ U) :
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U U'
    let A := (UniformFrontier.matrixCharge D p (c.profile x).1 (c.profile x).2 : ℝ) *
      ∑ J ∈ c.matrixChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J true)
    E c ≤ (Real.sqrt A) ^ 2 := by
  classical
  intro E A
  let hx := c.root_not_removed x hsel
  obtain ⟨v, hv, hvU⟩ := Finset.not_subset.mp hS
  have hz : ∀ᵐ z ∂gaussianGraphLaw G D p, c.contactScalarEnergy x hx z U U' = 0 := by
    filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (p := p) (NeZero.ne D) hp] with z hz
    rw [contactScalarEnergy, c.observedProfileEnergy_inactive _ U v hv hvU (hz (c.fullDeletion v) U), mul_zero]
  have hInt : Integrable (fun z ↦ c.contactScalarEnergy x hx z U U') (gaussianGraphLaw G D p) :=
    (integrable_const (0 : ℝ)).congr (hz.mono fun _ h ↦ h.symm)
  have hBound : (∫ z, c.contactScalarEnergy x hx z U U' ∂gaussianGraphLaw G D p) ≤ 0 := by
    rw [integral_congr_ae hz, integral_zero]
  have h := c.gaussianErrorMean_active_contact_of_scalar hD x hx hp hsel U U' hxU hxU' 0 hInt hBound
  dsimp only at h
  rw [uniform_matrixCharge_eq D p (c.profile x).1 (c.profile x).2,
    c.all_matrixChild_means_eq_matrixChoices (D := D) x hp U U', Real.sqrt_zero, add_zero] at h
  exact h

set_option maxHeartbeats 900000 in
/-- The contact estimate also holds if a spectator is inactive. If some
selected endpoint is inactive, take that profile first and the scalar
correction vanishes almost everywhere. -/
theorem gaussianErrorMean_common_active_contact_at [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V)
    (hp : 1 < p) (hsel : 0 < (c.profile x).1) (U U' : Finset V) (hxU : x ∈ U) (hxU' : x ∈ U') :
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U U'
    let A := (UniformFrontier.matrixCharge D p (c.profile x).1 (c.profile x).2 : ℝ) *
      ∑ J ∈ c.matrixChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J true)
    let B := (UniformFrontier.scalarCharge D p (c.profile x).1 (c.profile x).2 : ℝ) *
      (∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)) *
      ∑ J ∈ c.scalarChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J false)
    E c ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
  intro E A B
  have lift (h : E c ≤ (Real.sqrt A) ^ 2) : E c ≤ (Real.sqrt A + Real.sqrt B) ^ 2 :=
    h.trans (pow_le_pow_left₀ (Real.sqrt_nonneg A) (le_add_of_nonneg_right (Real.sqrt_nonneg B)) 2)
  by_cases hS : c.selectedEndpoints ⊆ U
  · by_cases hS' : c.selectedEndpoints ⊆ U'
    · exact c.gaussianErrorMean_active_contact_at hD x hp hsel U U' hS hS'
    · apply lift
      simpa only [gaussianErrorMean_swap (D := D) (p := p) _ U U'] using
        c.gaussianErrorMean_active_contact_inactive_spectator (D := D) (p := p) hD x hp hsel U' U hxU' hxU hS'
  · exact lift (c.gaussianErrorMean_active_contact_inactive_spectator hD x hp hsel U U' hxU hxU' hS)

end PEPSProofs.FrontierFive.Cut
