import PEPSProofs.CheckerboardProjectionMean
import PEPSProofs.CheckerboardDeletionRectangular
import PEPSProofs.CheckerboardStarStep
import PEPSProofs.FrontierContactScalarMass

/-! Both fresh-input energies in fd:eq:checker6children.  The two sums
use the same history and the same network with x deleted. -/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight)
open FrontierTracelessBasis (Direction)
open CheckerboardStar (Inputs inputDivisor spectators)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

local instance (c : Cut G) (x : V) : DecidableEq (c.OtherSelectedEdge x) := Classical.decEq _

open Classical in
/-- Retain all fresh legs. With spectators use their traceless coordinates
(V in the paper), otherwise trace them out (U₁). -/
def checkerboardInputEnergy (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (B U : Finset V) (keep : Bool) : ℝ :=
  let d := c.fullDeletion x
  let Δ := checkerboardChildMarginal c x hx (d.cutState A U - d.cutState A B)
  if keep then
    ∑ j : c.OtherSelectedEdge x → Direction D, ‖readRight Δ (indexedObservable j)‖ ^ 2
  else c.contactScalarMass x hx A B U

theorem checkerboard_input_expansion [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (B U : Finset V) (keep : Bool) :
    checkerboardInputEnergy c x hx A B U keep =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        (c.child x J keep).observedErrorAt A B U := by
  unfold checkerboardInputEnergy
  dsimp only
  rw [checkerboardChildMarginal_sub, checkerboardChildMarginal_cutState,
    checkerboardChildMarginal_cutState]
  cases keep <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact c.contactScalarMass_eq_scalar_children x hx A B U
  · exact c.sum_contact_spectator_mass_eq_children x hx A B U

theorem checkerboard_child_no_spectators (c : Cut G) (x : V) (hs : spectators c x = ∅)
    (J : Finset V) : c.child x J true = c.child x J false := by
  have ht : c.selected.filter (fun e ↦ e.1 ≠ x) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp he
    have h : e.1 ∈ spectators c x := Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hm⟩
    simp [hs] at h
  unfold Cut.child Cut.eraseRoot
  congr 1
  simp [ht]

theorem checkerboard_input_no_spectators [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hs : spectators c x = ∅) (A : SiteRows G D p) (B U : Finset V) :
    checkerboardInputEnergy c x hx A B U true = c.contactScalarMass x hx A B U := by
  rw [checkerboard_input_expansion, c.contactScalarMass_eq_scalar_children x hx A B U]
  simp_rw [checkerboard_child_no_spectators c x hs]

/-- One common weight for all choices of retained fresh legs. -/
theorem checkerboard_input_integral [NeZero D] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : Ω → SiteRows G D p)
    (B U : Finset V) (keep : Bool) (w : Ω → ℝ)
    (hi : ∀ J : Finset V, Integrable
      (fun z ↦ w z * (c.child x J keep).observedErrorAt (A z) B U) μ) :
    Integrable (fun z ↦ w z * checkerboardInputEnergy c x hx (A z) B U keep) μ ∧
    (∫ z, w z * checkerboardInputEnergy c x hx (A z) B U keep ∂μ) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        ∫ z, w z * (c.child x J keep).observedErrorAt (A z) B U ∂μ := by
  let a := fun J : Finset V ↦ (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card
  let g := fun (J : Finset V) (z : Ω) ↦ w z * (c.child x J keep).observedErrorAt (A z) B U
  have he (z) : w z * checkerboardInputEnergy c x hx (A z) B U keep =
      ∑ J ∈ (c.freshNeighbors x).powerset, a J * g J z := by
    rw [checkerboard_input_expansion, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp_rw [he]
  have h (J) : Integrable (fun z ↦ a J * g J z) μ := (hi J).const_mul _
  refine ⟨integrable_finsetSum _ (fun J _ ↦ h J), ?_⟩
  rw [integral_finsetSum _ (fun J _ ↦ h J)]
  exact Finset.sum_congr rfl fun J _ ↦ integral_const_mul (a J) (g J)

variable [NeZero D] [NeZero p]

/-- The unit-weight version keeps the given outcomes fixed throughout. -/
theorem checkerboard_input_prescribed (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H : Finset V) (h : H → Fin p) (B U : Finset V) (keep : Bool) :
    let A := fun z : gaussianGraphSamples G D p ↦ bornDefectRows (gaussianGraphRows z) H h
    let μ := gaussianGraphLaw G D p
    Integrable (fun z ↦ checkerboardInputEnergy c x hx (A z) B U keep) μ ∧
    (∫ z, checkerboardInputEnergy c x hx (A z) B U keep ∂μ) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        ∫ z, (c.child x J keep).observedErrorAt (A z) B U ∂μ := by
  intro A μ
  simpa only [one_mul] using checkerboard_input_integral μ c x hx A B U keep (fun _ ↦ 1)
    (fun J ↦ (checkerboard_observed_integrable (NeZero.ne D) (c.child x J keep) H h B U).const_mul 1)

/-- Weight after deleting x, before deciding which fresh legs to keep. -/
def checkerboardInputScore (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (keep : Bool) (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
    checkerboardInputEnergy c x hx (bornDefectRows (gaussianGraphRows z) H h) B U keep

theorem checkerboard_input_weighted (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) (h : H → Fin p) :
    let μ := gaussianGraphLaw G D p
    Integrable (checkerboardInputScore c x hx H U B keep h) μ ∧
    (∫ z, checkerboardInputScore c x hx H U B keep h z ∂μ) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        ∫ z, bornTiltWeight (gaussianGraphRows z) H (U \ (c.child x J keep).removed) h *
          (c.child x J keep).observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B U ∂μ := by
  intro μ
  exact checkerboard_input_integral μ c x hx
    (fun z ↦ bornDefectRows (gaussianGraphRows z) H h) B U keep
    (fun z ↦ bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h)
    (fun J ↦ checkerboard_tilted_observed_integrable (NeZero.ne D) hp (c.child x J keep) H h B U)

def checkerboardInputMean (D : ℕ) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ) (keep : Bool) :=
  (∑ h : H → Fin p, ∫ z, checkerboardInputScore c x hx H U B keep h z ∂gaussianGraphLaw G D p) /
    (p : ℝ) ^ H.card

/-- Both identities in fd:eq:checker6children, with the full history count
divided out once. In particular the empty subset is present. -/
theorem checkerboard_input_mean (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) :
    checkerboardInputMean D c x hx H U B p keep =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        checkerboardCutMean D (c.child x J keep) H U B p := by
  unfold checkerboardInputMean
  simp_rw [fun h ↦ (checkerboard_input_weighted (D := D) hp c x hx H U B keep h).2]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.mul_sum, checkerboardCutMean, mul_div_assoc]

theorem checkerboard_input_six_rows (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) :
    checkerboardInputMean 6 c x hx H U B p keep =
      ∑ J : Inputs c x, checkerboardCutMean 6 (c.child x J.val keep) H U B p /
        (inputDivisor c x J : ℝ) := by
  rw [checkerboard_input_mean hp, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp J.property)]
  rw [inputDivisor, Nat.cast_pow, one_div, inv_pow, div_eq_mul_inv, mul_comm]

theorem checkerboard_input_six (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) :
    checkerboardInputMean 6 c x hx H U B 2 keep =
      ∑ J : Inputs c x, checkerboardCutMean 6 (c.child x J.val keep) H U B 2 /
        (inputDivisor c x J : ℝ) := by
  exact checkerboard_input_six_rows (by decide : 1 < 2) c x hx H U B keep

omit [NeZero D] [NeZero p] in
theorem checkerboard_input_nonneg (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (keep : Bool) :
    0 ≤ checkerboardInputMean D c x hx H U B p keep := by
  refine div_nonneg (Finset.sum_nonneg fun h _ ↦ integral_nonneg fun z ↦
    mul_nonneg (bornTiltWeight_nonneg _ _ _ _) ?_) (by positivity)
  unfold checkerboardInputEnergy
  dsimp only
  split
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact sq_nonneg _

theorem checkerboard_input_mean_no_spectators (hp : 1 < p)
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hs : spectators c x = ∅) (H U B : Finset V) :
    checkerboardInputMean D c x hx H U B p true = checkerboardInputMean D c x hx H U B p false := by
  rw [checkerboard_input_mean hp, checkerboard_input_mean hp]
  simp_rw [checkerboard_child_no_spectators c x hs]

end PEPSProofs.ReadoutBorn
