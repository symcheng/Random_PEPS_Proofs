import PEPSProofs.CheckerboardCurveBoundary
import PEPSProofs.CheckerboardCurveOrdinary
import PEPSProofs.CheckerboardCurveTorus
import PEPSProofs.CheckerboardMixedMatrix
import PEPSProofs.CheckerboardWardGaussian
import PEPSProofs.CheckerboardWardSpectator
import PEPSProofs.CheckerboardLocalMoments
import PEPSProofs.CheckerboardSevenSupportGeometry

/-! Use the two protected charges of a measured three-input black site
in the same erasure recursion as all other local profiles. -/

open TNLean.PEPS (TorusVertex torusGraph)
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cbWard_spectator_nonneg (c : Cut G) (black : V → Bool) (x : V) :
    0 ≤ cbWardSpectatorFactor c black x := by
  refine Finset.prod_nonneg fun y _ ↦ ?_
  exact_mod_cast endpointHaar_nonneg c black y

def CheckerboardHardBlack (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hm : x ∈ H) : Prop :=
  CheckerboardWardEstimates c x hx H U B hm true 1 ∧
    CheckerboardWardEstimates c x hx H U B hm false (cbWardSpectatorFactor c black x)

/-- The exact constants are smaller than both printed upper bounds.
The inequalities on charges themselves allow zero input energy. -/
theorem cbWard_hard_black_squares (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (hm : x ∈ H) (h : CheckerboardHardBlack c black x hx H U B hm) :
    let E := checkerboardLocalMean 6 c x hx H U B 2
    E cbMatrix ≤ cbWardPrice true * checkerboardInputMean 6 c x hx H U B 2 true ∧
      E cbScalar ≤ cbWardPrice false * checkerboardScalarInput c black x hx H U B := by
  intro E
  have ht := cbWard_graph_price c x hx hsel H U B hu hb hm true zero_le_one h.1
  rw [one_mul] at ht
  exact ⟨ht, cbWard_graph_price c x hx hsel H U B hu hb hm false
    (cbWard_spectator_nonneg c black x) h.2⟩

theorem cbWard_mixed_moments (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B)
    (hm : x ∈ H) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (h : CheckerboardHardBlack c black x hx H U B hm) :
    CheckerboardMixedMoments c black x hx H U B := by
  obtain ⟨hM, hS⟩ := cbWard_hard_black_squares c black x hx hsel H U B hu hb hm h
  refine ⟨hM.trans (mul_le_mul_of_nonneg_right ?_ (checkerboard_input_nonneg _ _ _ _ _ _ _)),
    hS.trans (mul_le_mul_of_nonneg_right ?_ (checkerboard_scalar_input_nonneg _ _ _ _ _ _ _)),
    fun _ hne ↦ (hne ⟨decide_eq_true hm, ho, ht⟩).elim⟩
  · exact cbWard_hardBlack.1.le.trans (by norm_num [checkerboardMatrixRate, hm, ho, ht])
  · exact cbWard_hardBlack.2.le.trans (by norm_num [checkerboardScalarRate, hm, ho, ht])

/-- Higher physical dimension, measured black root with profile (1,0).
The active and fully traced inputs come from the same Gaussian graph.
No angle comparison or moment estimate is assumed. -/
theorem HigherWard.hard_black_squares {p : ℕ} (hp : 3 ≤ p) (c : Cut G) (black : V → Bool)
    (x : V) (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints)
    (H U B : Finset V) (hm : x ∈ H) (hH : ∀ v ∈ H, black v = true)
    (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (h3 : (c.freshNeighbors x).card = 3) (hf : c.freshNeighbors x ⊆ U)
    (hg : c.freshNeighbors x ⊆ B) (hd : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    let E := checkerboardLocalMean 6 c x hx H U B p
    E cbMatrix ≤ cbWardPrice true * checkerboardInputMean 6 c x hx H U B p true ∧
    E cbScalar ≤ cbWardPrice false *
      (cbWardSpectatorFactor c black x * checkerboardInputMean 6 c x hx H U B p false) := by
  have hp' : 1 < p := by omega
  have hu := hU hsel
  have hb := hB hsel
  have hR := cbWard_spectator_nonneg c black x
  have hm₁ := cbWard_matrix_reduction hp' c x hx hsel ho ht H U B hm hu hb
  have hs₁ := cbWard_scalar_reduction hp' c black x hx hsel ho ht H U B hm hH hU hB
  have hm₂ := cbWard_ray_of_probes hp' c x hx H U B hm true zero_le_one hm₁
  have hs₂ := cbWard_ray_of_probes hp' c x hx H U B hm false hR hs₁
  have hM := HigherWard.graph_price_of_angles c x hx H U B true hp hsel hu hb hm h3 hf hg hd
    zero_le_one (cbWard_angles_of_ray hp' c x hx H U B hm true zero_le_one hm₂)
  rw [one_mul] at hM
  exact ⟨hM, HigherWard.graph_price_of_angles c x hx H U B false hp hsel hu hb hm h3 hf hg hd
    hR (cbWard_angles_of_ray hp' c x hx H U B hm false hR hs₂)⟩

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

theorem cbWard_three_ordinary (hEven : 2 ∣ L) (phase : ZMod 2) (H : Finset TV)
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hm : x ∈ H)
    (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0) :
    (c.freshNeighbors x).card = 3 ∧
      ∀ y ∈ c.freshNeighbors x, checkerboardSevenBlack hEven phase y = false ∧ y ∉ H := by
  constructor
  · have he := c.profile_fresh_sum x
    rw [torus_degree_four x, ho, ht] at he
    omega
  intro y hy
  have ha : (TG).Adj x y := SimpleGraph.mem_neighborFinset _ _ _ |>.mp (Finset.mem_sdiff.mp hy).1
  have hn := checkerboardSevenBlack_adj hEven phase ha
  rw [hH x hm] at hn
  exact ⟨Bool.eq_false_iff.mpr (Ne.symm hn), fun h ↦ hn (hH y h).symm⟩

/-- The two upper bounds of fd:eq:checker6hardblack at a measured
singleton on the even square torus, including the spectator product.
The inequalities remain valid if the respective input energy vanishes. -/
theorem HigherWard.measured_three {p : ℕ} (hp : 3 ≤ p) (hEven : 2 ∣ L) (phase : ZMod 2)
    (H B : Finset TV) (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints)
    (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hm : x ∈ H) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0) :
    let E := checkerboardLocalMean 6 c x hx H Finset.univ B p
    E cbMatrix ≤ 10753 / 10000 * checkerboardInputMean 6 c x hx H Finset.univ B p true ∧
    E cbScalar ≤ 1979 / 10000 * (cbWardSpectatorFactor c (checkerboardSevenBlack hEven phase) x *
      checkerboardInputMean 6 c x hx H Finset.univ B p false) := by
  obtain ⟨h3, hw⟩ := cbWard_three_ordinary hEven phase H hH c x hm ho ht
  have hB : c.selectedEndpoints ⊆ B := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact hall e he
  obtain ⟨hM, hS⟩ := HigherWard.hard_black_squares hp c _ x hx hsel H Finset.univ B hm hH ho ht
    (Finset.subset_univ _) hB h3 (Finset.subset_univ _) hsub (fun y hy ↦ (hw y hy).2)
  exact ⟨hM.trans (mul_le_mul_of_nonneg_right cbWard_hardBlack.1.le
    (checkerboard_input_nonneg _ _ _ _ _ _ _)),
    hS.trans (mul_le_mul_of_nonneg_right cbWard_hardBlack.2.le
      (mul_nonneg (cbWard_spectator_nonneg c _ x) (checkerboard_input_nonneg _ _ _ _ _ _ _)))⟩

/-- Both mixed charges at a measured root with one selected leg,
no other cut leg and three ordinary white inputs. -/
theorem cbWard_measured_three (hEven : 2 ∣ L) (phase : ZMod 2) (H B : Finset TV)
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints)
    (hb : x ∈ B) (hsub : c.freshNeighbors x ⊆ B) (hall : ∀ e ∈ c.selected, e.1 ∈ B)
    (hm : x ∈ H) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0) :
    CheckerboardMixedMoments c (checkerboardSevenBlack hEven phase) x hx H Finset.univ B := by
  obtain ⟨hcard, hwhite⟩ := cbWard_three_ordinary hEven phase H hH c x hm ho ht
  have hcomp (k : Bool) := cbWard_gaussian_moments c x hx H Finset.univ B k hcard
    (Finset.subset_univ _) hsub fun y hy ↦ (hwhite y hy).2
  have hB : c.selectedEndpoints ⊆ B := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact hall e he
  exact cbWard_mixed_moments c _ x hx hsel H _ B (Finset.mem_univ _) hb hm ho ht
    ⟨cbWard_from_components c x hx hcard H _ B hm true zero_le_one (hcomp true)
        (cbWard_matrix_reduction (by decide : 1 < 2) c x hx hsel ho ht H _ B hm (Finset.mem_univ _) hb),
      cbWard_from_components c x hx hcard H _ B hm false (cbWard_spectator_nonneg c _ x) (hcomp false)
        (cbWard_scalar_reduction (by decide : 1 < 2) c _ x hx hsel ho ht H _ B hm hH (Finset.subset_univ _) hB)⟩

/-- The signed bound in fd:eq:checker6signed. Both squared terms
are supplied independently by `cbMixed_matrix` and `cbMixed_scalar`. -/
def CheckerboardSignedMoment (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (p : ℕ := 2) : Prop :=
  let E := checkerboardLocalMean 6 c x hx H U B p
  let m := decide (x ∈ H)
  let o := (c.profile x).1
  let t := (c.profile x).2
  let X := checkerboardInputMean 6 c x hx H U B p true
  (-(2 * E cbCross) ≤ 373 / (50 * (rows m o t : ℝ)) * checkerboardMatrixRate m o t *
    Real.sqrt (X * checkerboardScalarInput c black x hx H U B p))

/-- The measured profile (1,0) and all spectator-free cuts are covered. -/
def CheckerboardWardMoments (G : SimpleGraph V) [DecidableRel G.Adj]
    (black : V → Bool) (H B : Finset V) (p : ℕ := 2) : Prop :=
  ∀ (c : Cut G) (x : V) (hsel : x ∈ c.selectedEndpoints),
    x ∈ B → c.freshNeighbors x ⊆ B → (∀ e ∈ c.selected, e.1 ∈ B) →
    (c.freshNeighbors x).Nonempty →
    let hx := c.root_not_removed x (c.selectedEndpoints_profile_pos x hsel)
    ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0) →
    spectators c x ≠ ∅ → decide (x ∈ H) = black x →
      CheckerboardSignedMoment c black x hx H Finset.univ B p

theorem cbWard_torus_moments (hEven : 2 ∣ L) (phase : ZMod 2) (H B : Finset TV)
    (hH : ∀ v ∈ H, checkerboardSevenBlack hEven phase v = true)
    (h : CheckerboardWardMoments (TG) (checkerboardSevenBlack hEven phase) H B) :
    CheckerboardFreshMoments (TG) (checkerboardSevenBlack hEven phase) H B := by
  intro c x hsel hb hsub hall hf hx
  by_cases hh : x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0
  · obtain ⟨h3, hw⟩ := cbWard_three_ordinary hEven phase H hH c x hh.1 hh.2.1 hh.2.2
    refine ⟨fun _ ↦ cbWard_measured_three hEven phase H B hH c x hx hsel hb hsub hall
      hh.1 hh.2.1 hh.2.2, fun hs ↦ ?_⟩
    refine cbCurve_curvature c x hx H _ B (Finset.mem_univ _) hb hh.1 hh.2.1 hh.2.2 h3
      (Finset.subset_univ _) hsub (fun v hv ↦ (hw v hv).2) ?_
    exact cbCurve_slices_of_trace_one c x hx H _ B hs hh.2.1 hh.2.2 hh.1 (Finset.mem_univ _)
      hb h3 (Finset.subset_univ _) hsub (fun v hv ↦ (hw v hv).2)
      cbCurve_trace_one_six
  · refine ⟨fun hs ↦ ?_, fun hs ↦
      cbCurve_ordinary_curvature c x hx H _ B hs (c.selectedEndpoints_profile_pos x hsel)
        hh (Finset.mem_univ _) hb⟩
    have hB : c.selectedEndpoints ⊆ B := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact hall e he
    exact ⟨cbMixed_matrix c x hx H _ B hsel (Finset.mem_univ _) hb hh,
      cbMixed_scalar c x hx H _ B _ hsel hH (Finset.subset_univ _) hB hh,
      fun he _ ↦ h c x hsel hb hsub hall hf hh hs he⟩

end PEPSProofs.ReadoutBorn
