import PEPSProofs.CheckerboardWardProbes
import PEPSProofs.CheckerboardWardTable
import PEPSProofs.CheckerboardRootProjections

/-! The three-site product in fd:eq:checker6purity and its passage
through fd:eq:checker6children. The component estimates on a fixed
selection of fresh legs are still hypotheses. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

/-- The two rows of the Haar table after division by the signal factor.
Here j counts selected fresh legs, excluding the spectators. -/
def cbWardLegPrice (second : Bool) (j : ℕ) : ℝ :=
  cbWardHaarPrice second false ^ (3 - j) * cbWardHaarPrice second true ^ j

theorem cbWard_leg_prices {j : ℕ} (hj : j ≤ 3) :
    cbWardLegPrice false j < 274 / 1000 ∧ cbWardLegPrice true j < 94 / 1000 := by
  obtain ⟨hu, hs, hu', hs'⟩ := cbWard_haar_table
  interval_cases j <;> norm_num [cbWardLegPrice, hu, hs, hu', hs']

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The score of a single orthogonal component, before its power of 1/6.
All children have the same removed set and hence the same tilt. -/
def cbWardComponent {r : ℕ} (c : Cut G) (x : V) (H U B : Finset V) (keep : Bool)
    (J : Finset V) (h : H → Fin r) (z : gaussianGraphSamples G 6 r) :=
  bornTiltWeight (gaussianGraphRows z) H (U \ (c.child x J keep).removed) h *
    (c.child x J keep).observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U

theorem cbWard_component_integrable {r : ℕ} (hr : 1 < r) (c : Cut G) (x : V) (H U B : Finset V)
    (keep : Bool) (J : Finset V) (h : H → Fin r) :
    Integrable (cbWardComponent c x H U B keep J h) (gaussianGraphLaw G 6 r) := by
  let _ : NeZero r := ⟨by omega⟩
  exact checkerboard_tilted_observed_integrable (by decide : 6 ≠ 0) hr
    (c.child x J keep) H h B U

theorem cbWard_component_nonneg {r : ℕ} (c : Cut G) (x : V) (H U B : Finset V)
    (keep : Bool) (J : Finset V) :
    0 ≤ cbWardMass (gaussianGraphLaw G 6 r) (cbWardComponent c x H U B keep J) := by
  refine Finset.sum_nonneg fun h _ ↦ integral_nonneg fun z ↦ ?_
  exact mul_nonneg (bornTiltWeight_nonneg _ _ _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Reweight the orthogonal decomposition by the same arbitrary observable
on each child. This will be applied to 1, purity, and purity squared. -/
theorem cbWard_component_sum {r : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) (F : (H → Fin r) → gaussianGraphSamples G 6 r → ℝ)
    (hi : ∀ J h, Integrable (fun z ↦ F h z * cbWardComponent c x H U B keep J h z)
      (gaussianGraphLaw G 6 r)) :
    let μ := gaussianGraphLaw G 6 r
    cbWardMass μ (fun h z ↦ F h z * checkerboardInputScore c x hx H U B keep h z) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (6 : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        cbWardMass μ (fun h z ↦ F h z * cbWardComponent c x H U B keep J h z) := by
  intro μ
  unfold cbWardMass
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  let A := fun z : gaussianGraphSamples G 6 r ↦ bornDefectRows (gaussianGraphRows z) H h
  let w := fun z : gaussianGraphSamples G 6 r ↦
    F h z * bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  have hr (J) : (c.child x J keep).removed = (c.fullDeletion x).removed := rfl
  have hJ (J) : Integrable (fun z ↦ w z * (c.child x J keep).observedErrorAt (A z) B U) μ := by
    simpa only [w, A, cbWardComponent, hr, ← mul_assoc] using hi J h
  simpa only [w, A, checkerboardInputScore, cbWardComponent, hr, Nat.cast_ofNat, mul_assoc] using
    (checkerboard_input_integral μ c x hx A B U keep w hJ).2

theorem cbWard_component_bound {r : ℕ} (hr : 1 < r) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) (F : (H → Fin r) → gaussianGraphSamples G 6 r → ℝ)
    (hi : ∀ J h, Integrable (fun z ↦ F h z * cbWardComponent c x H U B keep J h z)
      (gaussianGraphLaw G 6 r)) (K : ℝ)
    (hh : ∀ J ∈ (c.freshNeighbors x).powerset,
      cbWardMass (gaussianGraphLaw G 6 r) (fun h z ↦ F h z * cbWardComponent c x H U B keep J h z)
        ≤ K * cbWardMass (gaussianGraphLaw G 6 r) (cbWardComponent c x H U B keep J)) :
    let μ := gaussianGraphLaw G 6 r
    let w := checkerboardInputScore (D := 6) (p := r) c x hx H U B keep
    cbWardMass μ (fun h z ↦ F h z * w h z) ≤ K * cbWardMass μ w := by
  intro μ w
  have h1 := cbWard_component_sum c x hx H U B keep (fun _ _ ↦ 1) fun J h ↦
    (cbWard_component_integrable hr c x H U B keep J h).const_mul 1
  simp only [one_mul] at h1
  unfold w
  rw [cbWard_component_sum c x hx H U B keep F hi, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hh J hJ) (by positivity)

/-- Passing the same pair of moment bounds through the orthogonal
decomposition only uses integrability and nonnegative component weights. -/
theorem cbWard_input_moments {r : ℕ} (hr : 1 < r) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) {a b : ℝ}
    (t : (H → Fin r) → gaussianGraphSamples G 6 r → ℝ) (ht : ∀ h, Measurable (t h))
    (hb : ∀ h z, t h z ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ J ∈ (c.freshNeighbors x).powerset,
      cbWardMomentBounds a b (gaussianGraphLaw G 6 r) (cbWardComponent c x H U B keep J) t) :
    cbWardMomentBounds a b (gaussianGraphLaw G 6 r)
      (checkerboardInputScore c x hx H U B keep) t := by
  have hI (J h) := cbWard_signal (cbWard_component_integrable hr c x H U B keep J h)
    (ht h) (ae_of_all _ (hb h))
  exact ⟨cbWard_component_bound hr c x hx H U B keep t (fun J h ↦ (hI J h).1) _
    (fun J hJ ↦ (hC J hJ).1),
    cbWard_component_bound hr c x hx H U B keep (fun h z ↦ t h z ^ 2) (fun J h ↦ (hI J h).2) _
      (fun J hJ ↦ (hC J hJ).2)⟩

/-- Two estimates after the local twirls, with the actual number j
of selected signal legs. The first argument may include spectators. -/
def cbWardOneComponent {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    (w t : I → Ω → ℝ) (j : ℕ) : Prop :=
  cbWardMass μ (fun h z ↦ t h z * w h z) ≤ cbWardLegPrice false j * cbWardMass μ w ∧
  cbWardMass μ (fun h z ↦ t h z ^ 2 * w h z) ≤ cbWardLegPrice true j * cbWardMass μ w

def cbWardComponentBounds (c : Cut G) (x : V) (H U B : Finset V) (keep : Bool)
    (t : (H → Fin 2) → gaussianGraphSamples G 6 2 → ℝ) : Prop :=
  ∀ J ∈ (c.freshNeighbors x).powerset, keep = true ∨ J.Nonempty →
    cbWardOneComponent (gaussianGraphLaw G 6 2) (cbWardComponent c x H U B keep J) t J.card

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

/-- With no selected legs and no spectators the two normalized states
are equal almost surely. This needs no twirl estimate. -/
theorem cbWard_component_empty (c : Cut (TG)) (x : TV) (H U B : Finset TV)
    (t : (H → Fin 2) → gaussianGraphSamples (TG) 6 2 → ℝ) :
    cbWardOneComponent (gaussianGraphLaw (TG) 6 2)
      (cbWardComponent c x H U B false ∅) t 0 := by
  have he : (c.child x ∅ false).selected = ∅ := by simp [Cut.child, Cut.eraseRoot]
  have hw (h : H → Fin 2) : cbWardComponent c x H U B false ∅ h =ᵐ[gaussianGraphLaw (TG) 6 2] 0 := by
    filter_upwards [gaussianGraph_bornDefect_ae_pos (by decide : 6 ≠ 0) (by decide : 2 ≠ 0)
      H h] with z hz
    exact mul_eq_zero_of_right _ (checkerboard_observed_empty _ B U _ he hz)
  have hz (F : (H → Fin 2) → gaussianGraphSamples (TG) 6 2 → ℝ) :
      cbWardMass (gaussianGraphLaw (TG) 6 2)
        (fun h z ↦ F h z * cbWardComponent c x H U B false ∅ h z) = 0 := by
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    exact (integral_congr_ae (show (fun z ↦ F h z * cbWardComponent c x H U B false ∅ h z)
      =ᵐ[gaussianGraphLaw (TG) 6 2] (fun _ ↦ (0 : ℝ)) from
      (hw h).mono fun z e ↦ mul_eq_zero_of_right _ e)).trans (integral_zero _ _)
  have h0 := hz (fun _ _ ↦ 1)
  simp only [one_mul] at h0
  unfold cbWardOneComponent
  rw [hz t, hz (fun h z ↦ t h z ^ 2), h0, mul_zero, mul_zero]
  exact ⟨le_rfl, le_rfl⟩

/-- Average the two bounds over every component, preserving the common
prefix weight. Only the scalar empty selection is discharged separately. -/
theorem cbWard_purity_of_components (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed)
    (hc : (c.freshNeighbors x).card = 3) (H U B : Finset TV) (keep : Bool)
    (t : (H → Fin 2) → gaussianGraphSamples (TG) 6 2 → ℝ) (ht : ∀ h, Measurable (t h))
    (hb : ∀ h z, t h z ∈ Set.Icc (0 : ℝ) 1)
    (ha : cbWardComponentBounds c x H U B keep t) :
    cbWardPurityBounds (gaussianGraphLaw (TG) 6 2)
      (checkerboardInputScore c x hx H U B keep) t := by
  have hC (J) (hJ : J ∈ (c.freshNeighbors x).powerset) :
      cbWardPurityBounds (gaussianGraphLaw (TG) 6 2) (cbWardComponent c x H U B keep J) t := by
    have hs : cbWardOneComponent (gaussianGraphLaw (TG) 6 2)
        (cbWardComponent c x H U B keep J) t J.card := by
      by_cases hk : keep = true ∨ J.Nonempty
      · exact ha J hJ hk
      push Not at hk
      obtain ⟨hk, hJ'⟩ := hk
      rw [Bool.eq_false_iff.mpr hk, hJ']
      exact cbWard_component_empty c x H U B t
    have hp := cbWard_leg_prices ((Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hc.le)
    have hw := cbWard_component_nonneg (r := 2) c x H U B keep J
    exact ⟨hs.1.trans (mul_le_mul_of_nonneg_right (hp.1.le.trans (by norm_num)) hw),
      hs.2.trans (mul_le_mul_of_nonneg_right (hp.2.le.trans (by norm_num)) hw)⟩
  exact cbWard_input_moments (by decide) c x hx H U B keep t ht hb hC

def CheckerboardWardComponentEstimates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) : Prop :=
  cbWardComponentBounds c x H U B keep (fun h z ↦ ‖cbWardActive c x hx H U h z‖ ^ 2) ∧
  cbWardComponentBounds c x H U B keep (fun _ z ↦ ‖cbWardFull c x hx U z‖ ^ 2)

theorem cbWard_from_components (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed)
    (hc : (c.freshNeighbors x).card = 3) (H U B : Finset TV) (hm : x ∈ H)
    (keep : Bool) {R : ℝ} (hR : 0 ≤ R)
    (h : CheckerboardWardComponentEstimates c x hx H U B keep)
    (hθ : CheckerboardWardProbeReduction c x hx H U B hm keep R) :
    CheckerboardWardEstimates c x hx H U B hm keep R := by
  obtain ⟨hA, hF⟩ := h
  have hfull : Measurable (cbWardFull (D := 6) (p := 2) c x hx U) := measurable_cbWardInput c x hx U
  refine ⟨cbWard_purity_of_components c x hx hc H U B keep _ ?_ ?_ hA,
    cbWard_purity_of_components c x hx hc H U B keep _ ?_ ?_ hF,
    cbWard_angles_of_ray (by decide : 1 < 2) c x hx H U B hm keep hR
      (cbWard_ray_of_probes (by decide : 1 < 2) c x hx H U B hm keep hR hθ)⟩
  · exact fun j ↦ measurable_cbWardNorm (measurable_cbWardActive c x hx H U j)
  · exact fun j z ↦ cbWard_input_range c x hx (bornDefectRows (gaussianGraphRows z) H j) U
  · exact fun _ ↦ measurable_cbWardNorm hfull
  · exact fun _ z ↦ cbWard_input_range c x hx (gaussianGraphRows z) U

end PEPSProofs.ReadoutBorn
