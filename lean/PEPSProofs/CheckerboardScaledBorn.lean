import PEPSProofs.CheckerboardScaledChild
import PEPSProofs.CheckerboardRootMargin
import PEPSProofs.CheckerboardInputEnergy
import PEPSProofs.FiveFullTorusBridge

/-! The two identities of fd:eq:checker6children on the same Gaussian draw.
Keep the physical history labels in both child means. Only the normalization
and the divisors of the comparison sums use the six-dimensional recursion. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open TNLean.PEPS (TorusVertex torusGraph)
open FrontierFive (Cut)
open FrontierHaar (boundaryFactor)
open CheckerboardStar (Inputs inputDivisor endpointHaar spectators)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def mean (D p : ℕ) (H U B : Finset TV) (a : Cut (TG)) : ℝ :=
  checkerboardCutMean D a H U B p

def X (D p : ℕ) (H U B : Finset TV) (c : Cut (TG)) (black : TV → Bool) (x : TV) : ℝ :=
  normalizedInput c black x true (mean D p H U B)

def Y (D p : ℕ) (H U B : Finset TV) (c : Cut (TG)) (black : TV → Bool) (x : TV) : ℝ :=
  (∏ v ∈ spectators c x, (endpointHaar c black v : ℝ)) *
    normalizedInput c black x false (mean D p H U B)

theorem mean_nonneg {d q : ℕ} [NeZero q] (a : Cut (TG)) (R W P : Finset TV) :
    0 ≤ mean d q R W P a := by
  exact checkerboardCutMean_nonneg a R W P

theorem X_nonneg {D p : ℕ} [NeZero p] (c : Cut (TG)) (black : TV → Bool)
    (x : TV) (H U B : Finset TV) : 0 ≤ X D p H U B c black x := by
  unfold X normalizedInput
  exact Finset.sum_nonneg fun J _ ↦ div_nonneg
    (div_nonneg (mean_nonneg _ _ _ _) (scale_pos _ _).le) (by positivity)

theorem Y_nonneg {D p : ℕ} [NeZero p] (c : Cut (TG)) (black : TV → Bool)
    (x : TV) (H U B : Finset TV) :
    0 ≤ Y D p H U B c black x := by
  refine mul_nonneg (Finset.prod_nonneg fun v _ ↦ ?_) ?_
  · exact_mod_cast CheckerboardStar.endpointHaar_nonneg c black v
  exact Finset.sum_nonneg fun J _ ↦ div_nonneg
    (div_nonneg (mean_nonneg _ _ _ _) (scale_pos _ _).le) (by positivity)

theorem Y_eq_X {D p : ℕ} (c : Cut (TG)) (black : TV → Bool)
    (x : TV) (H U B : Finset TV) (hs : spectators c x = ∅) :
    Y D p H U B c black x = X D p H U B c black x := by
  rw [X, Y, hs, Finset.prod_empty, one_mul]
  unfold normalizedInput
  simp_rw [checkerboard_child_no_spectators c x hs]

theorem mean_input {D p : ℕ} [NeZero D] [NeZero p] (hp : 3 ≤ p)
    (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed) (H U B : Finset TV) (keep : Bool) :
    checkerboardInputMean D c x hx H U B p keep = input c x D keep (mean D p H U B) := by
  exact checkerboard_input_mean (by omega : 1 < p) c x hx H U B keep

def R (b : Bool) (o t : ℕ) : ℚ := ratio b o t (4 - (o + t))

theorem R_eq [Fact (2 < L)] (c : Cut (TG)) (black : TV → Bool) (x : TV) :
    R (black x) (c.profile x).1 (c.profile x).2 =
      ratio (black x) (c.profile x).1 (c.profile x).2 (c.freshNeighbors x).card := by
  have h := (c.profile_fresh_sum x).trans (torus_degree_four x)
  unfold R
  congr 1
  omega

theorem matrix_mean [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hp : 3 ≤ p) (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (hx : x ∉ c.removed) (hs : x ∈ c.selectedEndpoints) (H U B : Finset TV)
    (hc : ∀ {v w}, (TG).Adj v w → black v ≠ black w) :
    checkerboardInputMean D c x hx H U B p true ≤
      scale c black * (R (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        X D p H U B c black x := by
  rw [mean_input hp, R_eq]
  exact matrix_input c black x hD hs (torus_degree_four x) hc (mean D p H U B)
    (fun d ↦ mean_nonneg d H U B)

def spectator {D p : ℕ} [NeZero D] (hD : 7 ≤ D) (hp : 3 ≤ p)
    (c : Cut (TG)) (x : TV) (H : Finset TV) : ℝ :=
  boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p))

theorem scalar_mean [Fact (2 < L)] {D p : ℕ} [NeZero D] [NeZero p]
    (hD : 7 ≤ D) (hp : 3 ≤ p) (c : Cut (TG)) (black : TV → Bool) (x : TV)
    (hx : x ∉ c.removed) (hs : x ∈ c.selectedEndpoints) (H U B : Finset TV)
    (hc : ∀ {v w}, (TG).Adj v w → black v ≠ black w)
    (hH : ∀ v ∈ H, black v = true) (hne : (spectators c x).Nonempty) :
    spectator hD hp c x H * checkerboardInputMean D c x hx H U B p false ≤
      scale c black * (R (black x) (c.profile x).1 (c.profile x).2 : ℝ) *
        (discount D (c.profile x).1 (c.profile x).2 : ℝ) * Y D p H U B c black x := by
  rw [mean_input hp, R_eq]
  exact scalar_input c black x hD hp hs torus_degree_four hc H hH hne (mean D p H U B)
    (fun d ↦ mean_nonneg d H U B)

theorem spectator_empty [Fact (2 < L)] {D p : ℕ} [NeZero D] (hD : 7 ≤ D) (hp : 3 ≤ p)
    (c : Cut (TG)) (black : TV → Bool) (x : TV) (H : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (hs : spectators c x = ∅) :
    spectator hD hp c x H ≤ 1 := by
  have h := spectator_bound c black hD hp (fun v ↦ (torus_degree_four v).le) x H hH
  simpa only [spectator, hs, Finset.card_empty, credit, ite_true, weight,
    Finset.prod_empty, one_mul] using h

end PEPSProofs.ReadoutBorn.CheckerboardScale
