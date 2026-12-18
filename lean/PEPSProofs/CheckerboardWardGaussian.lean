import PEPSProofs.CheckerboardWardWhiteSites

/-! The two weighted purity moment bounds on the Gaussian graph.
The same measure-preserving transformation realizes all three states
and the squared error, for both spectator choices. -/

open Matrix Finset MeasureTheory
open scoped Matrix Kronecker Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (AtVertex)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed)


open FrontierParseval (readRight readRight_one)

theorem cbWard_read_conjugate {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (K : Matrix I I ℂ) (T : Matrix (I × R) (I × R) ℂ) (F : Matrix R R ℂ) :
    let L := K ⊗ₖ (1 : Matrix R R ℂ)
    readRight (L * T * Lᴴ) F = K * readRight T F * Kᴴ := by
  intro L
  let Φ := (mulRightLinearMap I ℂ Kᴴ).comp (mulLeftLinearMap I ℂ K)
  have he : Matrix.tensorMapId Φ T = L * T * Lᴴ := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rw [Matrix.tensorMapId_apply]
    change (K * Matrix.bipartiteSlice T r s * Kᴴ) i j = _
    simp only [L, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
    simp [Matrix.bipartiteSlice]
  rw [← he, Cut.readRight_tensorMapId]
  rfl

variable {r : ℕ} (W : HigherWard.Rotations (c.FreshEdge x) r)

theorem cbWard_K_spin (M : HigherWard.Op (c.FreshEdge x) r) :
    cbWardK c x W * M * (cbWardK c x W)ᴴ = cbWardSpin W M := by
  unfold cbWardK cbWardSpin
  rw [Matrix.rectKronecker_conjTranspose]
  change _ * M * rectKronecker (fun i ↦ (W i).valᴴᴴ) = _
  simp only [Matrix.conjTranspose_conjTranspose]
  rfl

def CbWardConjugate (A A' : SiteRows G 6 r) (U : Finset V) : Prop :=
  cbWardChild c x hx A' U = cbWardKOld c x W * cbWardChild c x hx A U * (cbWardKOld c x W)ᴴ

theorem cbWard_purity_conjugate (A A' : SiteRows G 6 r) (U : Finset V)
    (hU : c.freshNeighbors x ⊆ U) (hr : CbWardConjugate c x hx W A A' U) :
    cbWardWhitePurity (cbWardChildDensity c x hx A U) W = ‖cbWardInput c x hx A' U‖ ^ 2 := by
  unfold CbWardConjugate at hr
  rw [← cbWard_child_purity c x hx A' hU, cbWardWhitePurity, cbWardChildDensity,
    cbWardChildDensity, hr, cbWardKOld, Matrix.partialTraceRight_kronecker_conj_of_right_isometry
      _ _ (by simp), cbWard_K_spin]

theorem cbWard_error_conjugate (A A' : SiteRows G 6 r) (U B : Finset V) (k : Bool) (J : Finset V)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hu : CbWardConjugate c x hx W A A' U) (hb : CbWardConjugate c x hx W A A' B) :
    cbWardChildError c x hx A U B k J W = (c.child x J k).observedErrorAt A' B U := by
  unfold CbWardConjugate at hu hb
  rw [← cbWard_child_observed c x hx J k A' U B hU hB]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [cbWardWhiteError, cbWardWhiteError, cbWard_spin_one, cbWardChildSignal, cbWardChildSignal,
    hu, hb, ← sub_mul, ← mul_sub, cbWardKOld, cbWard_read_conjugate, cbWard_K_spin]

variable (H U B : Finset V) (keep : Bool) (J : Finset V) (h : H → Fin r)

def cbWardPurityRows (active : Bool) (z : gaussianGraphSamples G 6 r) :=
  if active then bornDefectRows (gaussianGraphRows z) H h else gaussianGraphRows z

theorem cbWard_profile_trace (hd : 1 < r) (active : Bool) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 r,
      ((c.fullDeletion x).cutGram (cbWardPurityRows H h active z) U).trace ≠ 0 := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (by decide : 6 ≠ 0)
    hd, gaussianGraph_bornDefect_ae_pos (G := G) (by decide : 6 ≠ 0)
      (by omega : r ≠ 0) H h] with z hz hr
  have hp : 0 < partialContraction (cbWardPurityRows H h active z) U := by
    cases active
    · exact hz U
    · exact hr U
  exact Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ U hp (c.fullDeletion x)

theorem cbWard_profile_average (hd : 1 < r) (active : Bool) {P₀ : Finset V} (hp : c.freshNeighbors x ⊆ P₀)
    (hJ : J ⊆ c.freshNeighbors x) (h3 : (c.freshNeighbors x).card = 3)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    let μ := gaussianGraphLaw G 6 r
    let p := fun z ↦ ‖cbWardInput c x hx (cbWardPurityRows H h active z) P₀‖ ^ 2
    let f := cbWardComponent c x H U B keep J h
    (∫ z, p z * f z ∂μ) ≤ cbWardRowPrice r false J.card * ∫ z, f z ∂μ ∧
      (∫ z, p z ^ 2 * f z ∂μ) ≤ cbWardRowPrice r true J.card * ∫ z, f z ∂μ := by
  refine cbWard_component_of_rotation c x hx H U B keep J h hd hJ h3 hp (cbWardPurityRows H h active)
    (cbWard_profile_trace c x H P₀ h hd active) ?_ ?_
  · cases active
    · exact measurable_cbWardNorm (measurable_cbWardInput c x hx P₀)
    · exact measurable_cbWardNorm (measurable_cbWardActive c x hx H P₀ h)
  · intro Q
    obtain ⟨R, hR, he⟩ := cbWard_white_rotation c x hx Q H h hH
    refine ⟨R, hR, fun z ↦ ⟨?_, ?_⟩⟩
    · have hw := (he U hU z).1
      rw [cbWardRotatedComponent, cbWardComponent,
        cbWard_error_conjugate c x hx Q _ _ U B keep J hU hB (he U hU z).2.2 (he B hB z).2.2]
      exact congrArg (· * _) hw.symm
    · apply cbWard_purity_conjugate c x hx Q _ _ P₀ hp
      cases active
      · exact (he P₀ hp z).2.1
      · exact (he P₀ hp z).2.2

theorem cbWard_profile_bounds (active : Bool) {P₀ : Finset V} (hp : c.freshNeighbors x ⊆ P₀)
    (h3 : (c.freshNeighbors x).card = 3)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    cbWardComponentBounds c x H U B keep
      (fun h z ↦ ‖cbWardInput c x hx (cbWardPurityRows H h active z) P₀‖ ^ 2) := by
  intro T hT _
  have hθ (j) := cbWard_profile_average c x hx H U B keep T j (by decide : 1 < 2) active hp
    (mem_powerset.mp hT) h3 hU hB hH
  unfold cbWardOneComponent cbWardMass
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun j _ ↦ (hθ j).1, sum_le_sum fun j _ ↦ (hθ j).2⟩

/-- The component estimates required by the measured singleton branch
of fd:eq:checker6purity. Both choices of old-leg readout are allowed. -/
theorem cbWard_gaussian_moments (h3 : (c.freshNeighbors x).card = 3)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    CheckerboardWardComponentEstimates c x hx H U B keep := by
  exact ⟨cbWard_profile_bounds c x hx H U B keep true hU h3 hU hB hH,
    cbWard_profile_bounds c x hx H U B keep false hU h3 hU hB hH⟩

namespace HigherWard

/-- The two white-input purity moments under the original Gaussian law.
The comparison profile can be the whole region or the truncated region.
Only the purity profile changes, keeping the original Born weight. -/
theorem gaussian_moments (hd : 3 ≤ r) (active : Bool) {P₀ : Finset V}
    (hp : c.freshNeighbors x ⊆ P₀) (h3 : (c.freshNeighbors x).card = 3)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    cbWardMomentBounds (1 / 8) (1 / 8) (gaussianGraphLaw G 6 r)
      (checkerboardInputScore (D := 6) (p := r) c x hx H U B keep)
      (fun j z ↦ ‖cbWardInput c x hx (cbWardPurityRows H j active z) P₀‖ ^ 2) := by
  have hd' : 1 < r := by omega
  refine cbWard_input_moments hd' c x hx H U B keep _ ?_ ?_ ?_
  · intro j
    cases active
    · exact measurable_cbWardNorm (measurable_cbWardInput c x hx P₀)
    · exact measurable_cbWardNorm (measurable_cbWardActive c x hx H P₀ j)
  · exact fun j z ↦ cbWard_input_range c x hx (cbWardPurityRows H j active z) P₀
  · intro T hT
    apply cbWard_higher_moments
    intro j
    simpa only [cbWardRowPrice, ite_eq_right (show r ≠ 2 by omega)] using
      cbWard_profile_average c x hx H U B keep T j hd' active hp (mem_powerset.mp hT)
        h3 hU hB hH

/-- The two marginal states on the same Gaussian tensor draw give
the same majorant at every mixing angle, with the actual child weight.
Neither marginal requires an independent copy of the history. -/
theorem gaussian_angle (hd : 3 ≤ r) (hm : x ∈ H)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let μ := gaussianGraphLaw G 6 r
    let w := checkerboardInputScore (D := 6) (p := r) c x hx H U B keep
    cbWardMass μ (fun j z ↦
      cbWardFactor (cbWardCorrection keep) (cbWardJoint c x hx H U hm θ j z) * w j z) ≤
        cbWardAverage keep θ * cbWardMass μ w := by
  intro μ w
  have hd' : 1 < r := by omega
  let _ : NeZero r := ⟨by omega⟩
  have ha := measurable_cbWardActive (p := r) c x hx H U
  have hf : Measurable (cbWardFull (D := 6) (p := r) c x hx U) := measurable_cbWardInput c x hx U
  exact cbWard_mass_bound μ keep hθ
    (fun j ↦ (checkerboard_input_weighted (D := 6) hd' c x hx H U B keep j).1)
    (cbWard_input_nonneg c x hx H U B keep)
    (fun j ↦ measurable_cbWardNorm (ha j)) (fun _ ↦ measurable_cbWardNorm hf)
    (fun j ↦ measurable_cbWardBlockPurity (j ⟨x, hm⟩) (ha j) hf θ)
    (fun j ↦ ae_of_all _ fun z ↦ cbWard_input_range c x hx
      (bornDefectRows (gaussianGraphRows z) H j) U)
    (fun _ ↦ ae_of_all _ fun z ↦ cbWard_input_range c x hx (gaussianGraphRows z) U)
    (fun j z ↦ cbWard_purity_rows hd' (j ⟨x, hm⟩) (cbWardActive c x hx H U j z)
      (cbWardFull c x hx U z) hθ) cbWard_higher_rates
    (gaussian_moments c x hx H U B keep hd true hU h3 hU hB hH)
    (gaussian_moments c x hx H U B keep hd false hU h3 hU hB hH)

/-- With the white-site moments proved, the remaining hypothesis for a
measured black site is the fixed-angle root and spectator estimate. -/
theorem graph_price_of_angles (hd : 3 ≤ r) (hsel : x ∈ c.selectedEndpoints)
    (hu : x ∈ U) (hb : x ∈ B) (hm : x ∈ H)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    {R : ℝ} (hR : 0 ≤ R) (ha : CheckerboardWardAngles c x hx H U B hm keep R r) :
    checkerboardLocalMean 6 c x hx H U B r (cbWardSquare keep) ≤
      cbWardPrice keep * (R * checkerboardInputMean 6 c x hx H U B r keep) := by
  exact cbWard_graph_price_rows (by omega : 1 < r) cbWard_higher_rates c x hx hsel H U B
    hu hb hm keep hR (gaussian_moments c x hx H U B keep hd true hU h3 hU hB hH)
    (gaussian_moments c x hx H U B keep hd false hU h3 hU hB hH) ha

end HigherWard

end PEPSProofs.ReadoutBorn
