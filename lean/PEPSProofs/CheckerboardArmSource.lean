import PEPSProofs.CheckerboardArmExit
import PEPSProofs.CheckerboardStarTorusChild

/-! Exact star prices for traced children in the original torus chart. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration
open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

/-- Identify the four nonempty star shapes before applying a source tariff. -/
def cbArmShape (D : Finset (Fin 4)) : Fin 4 :=
  if D.card = 1 then 0 else if D.card = 2 then
    if D = {0,2} ∨ D = {1,3} then 1 else 2
  else 3

theorem cbArm_shape_rotation (shape turns : Fin 4) :
    cbArmShape ((starRepresentative shape).image (fun i ↦ turns + i)) = shape := by
  fin_cases shape <;> fin_cases turns <;> decide +kernel

def cbArmSource (receiver : Bool) (b : TV) (K : Finset TV) : ℝ :=
  let D := (Finset.univ : Finset (Fin 4)).filter fun i ↦ torusOffset b (starSpoke i) ∈ K
  if K = ∅ then 0 else (starPrice receiver (cbArmShape D) : ℝ)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem cbArm_source_nonneg (receiver : Bool) (b : TV) (K : Finset TV) :
    0 ≤ cbArmSource receiver b K := by
  have h : ∀ q : Bool, ∀ i : Fin 4, 0 ≤ starPrice q i := by decide +kernel
  unfold cbArmSource
  split
  · exact le_rfl
  · exact Rat.cast_nonneg.mpr (h _ _)

omit [NeZero L] [Fact (1 < L)] in
theorem cbArm_source_chart (receiver : Bool) (b : TV) (K : Finset TV) (hne : K ≠ ∅)
    (shape turns : Fin 4)
    (hK : K = (starRepresentative shape).image (fun i ↦ starTorusChart b turns (starSpoke i))) :
    cbArmSource receiver b K = (starPrice receiver shape : ℝ) := by
  have hi : Function.Injective (fun i ↦ torusOffset b (starSpoke i)) := by
    intro i j h
    exact starSpoke_injective (torusOffset_inj_of_inBox (r := 1) (Fact.out : 2 < L) b
      (starSpoke_inOffsetBox i) (starSpoke_inOffsetBox j) h)
  have hd : ((Finset.univ : Finset (Fin 4)).filter fun i ↦ torusOffset b (starSpoke i) ∈ K) =
      (starRepresentative shape).image (fun i ↦ turns + i) := by
    ext i
    rw [hK]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      starTorusChart, starQuarterTurn_spoke]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ hi.eq_iff
  simp only [cbArmSource, ite_eq_right hne, hd, cbArm_shape_rotation]

theorem cbArm_star_child (R : CBArmData L) (B : Finset TV) (black : TV → Bool) (d j k : ℕ)
    (hj : j < d) (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(black z)) shape : ℝ))
    (c : Cut (TG)) (b : TV) (hb : b ∈ c.selectedEndpoints)
    (K : Finset TV) (hK : K ⊆ c.freshNeighbors b) (hne : K ≠ ∅) :
    (99999 / 100000 : ℝ) ^ k * cbArmError R B j (c.eraseRoot b K hK false) ≤
      cbArmSource (!(black b)) b K := by
  have hcard := cbArm_card c b hb ⟨K, Finset.mem_powerset.mpr hK⟩
  obtain ⟨shape, turns, hs, _⟩ := starTorus_neighbors_classify (Fact.out : 2 < L) b K
    (hK.trans Finset.sdiff_subset) (Finset.nonempty_iff_ne_empty.mpr hne) hcard
  rw [cbArm_source_chart _ b K hne shape turns hs]
  refine le_trans (mul_le_of_le_one_left ?_ (pow_le_one₀ (by norm_num) (by norm_num)))
    (hstar j hj _ b shape turns ?_)
  · exact checkerboardMarginNormalizedError_nonneg _ _ (by norm_num) _ _ _
      (R.nonneg _)
  · have he : (c.eraseRoot b K hK false).selected = K.image (fun v ↦ (v, b)) := by
      simp [Cut.eraseRoot]
    rw [he, hs, starRepresentativeEdges, Finset.image_image, Finset.image_image]
    simp only [Function.comp_def, starTorusEdgeChart, starTorusChart_zero]

theorem cbWhite_scalar_source (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (hd : 10 < d)
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) :
    cbWhiteScalar R B d c (checkerboardSevenBlack hEven phase) x ≤
      cbWardSpectatorFactor c (checkerboardSevenBlack hEven phase) x *
        cbArmWeighted (c.freshNeighbors x) (cbArmSource true x) := by
  refine mul_le_mul_of_nonneg_left (cbArm_traced_le c x _ ?_ _ ?_) (cbWard_spectator_nonneg _ _ _)
  · intro y hy
    rw [cbArm_error_empty _ _ _ _ hy, mul_zero]
  intro K hK hne
  have hh := cbArm_star_child R B _ d (d - 1) 3 (by omega) hstar c x hx K hK hne
  rw [cbArm_white hEven phase c hw x hx] at hh
  exact hh

theorem cbArm_black_source (hEven : 2 ∣ L) (phase : ZMod 2) (R : CBArmData L) (B : Finset TV) (d : ℕ)
    (c : Cut (TG)) (hw : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (x : TV) (hx : x ∈ c.selectedEndpoints) (J : Inputs c x)
    (hd : 10 < d)
    (hstar : ∀ j < d, ∀ (a : Cut (TG)) (z : TV) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      cbArmError R B j a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (n : ℕ) (s : ArmContinuation (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) J.val (n + 1))
    (b : ↥(J.val \ s.done))
    (K : Finset TV) (hK : K ⊆ s.cut.freshNeighbors b.val) (hne : K ≠ ∅) :
    cbArmCost R B d J.val.card n (s.cut.eraseRoot b.val K hK false) ≤
      cbArmSource false b.val K := by
  have h := cbArm_branch hEven phase c hw x hx J
  have hb := h.2.2 b.val (Finset.mem_sdiff.mp b.property).1
  have hn := Finset.card_le_card (Finset.sdiff_subset (s := J.val) (t := s.done))
  rw [s.count_remaining] at hn
  have hj := cbArm_card c x hx J
  have hh := cbArm_star_child R B _ d (d - 1 - J.val.card + n) (3 - J.val.card + n)
    (by omega) hstar s.cut b.val (cbArm_remaining h.1 s b.property) K hK hne
  rw [hb] at hh
  exact hh

end PEPSProofs.ReadoutBorn
