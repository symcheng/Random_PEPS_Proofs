import PEPSProofs.CheckerboardFrontierMargin
import PEPSProofs.CheckerboardStarNormalizedCharge
import PEPSProofs.CheckerboardStarStartingPrices
import PEPSProofs.CheckerboardStarTorusWitnessWithHistory

/-! The raw local estimate need only hold inside the common region.
The geometric margin supplies that premise at every real deletion. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Normalize an admissible cavity error at the radial rate of the
witness. A cut outside the common neighborhood has auxiliary value zero. -/
noncomputable def checkerboardMarginNormalizedError (region : Finset V) (C : ℝ)
    (raw : Cut G → ℝ) (k : ℕ) (c : Cut G) : ℝ := by
  classical
  exact if c.FrontierWithin region k then raw c / (C * (99999 / 100000 : ℝ) ^ k) else 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem checkerboardMarginNormalizedError_of_margin (region : Finset V) (C : ℝ)
    (raw : Cut G → ℝ) (k : ℕ) (c : Cut G) (h : c.FrontierWithin region k) :
    checkerboardMarginNormalizedError region C raw k c =
      raw c / (C * (99999 / 100000 : ℝ) ^ k) := by
  simp only [checkerboardMarginNormalizedError, ite_eq_left h]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem checkerboardMarginNormalizedError_nonneg (region : Finset V) (C : ℝ) (hC : 0 ≤ C)
    (raw : Cut G → ℝ) (k : ℕ) (c : Cut G) (h : 0 ≤ raw c) :
    0 ≤ checkerboardMarginNormalizedError region C raw k c := by
  unfold checkerboardMarginNormalizedError
  split
  · exact div_nonneg h (mul_nonneg hC (pow_nonneg (by norm_num) k))
  · exact le_rfl

section Torus

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

local notation "Vₛ" => TorusVertex L L
local notation "Gₛ" => torusGraph L L

/-- Both starting prices apply to the same margin-normalized error used
by the actual deletion step. The Haar premise is used only at admissible
cuts, with a single normalization constant for all starting depths. -/
theorem starTorus_marginNormalizedStartingPrices (hL : 3 ≤ L) (hEven : 2 ∣ L)
    (phase : ZMod 2) (region : Finset Vₛ) (raw : Cut Gₛ → ℝ)
    (hZero : ∀ c, c.selected = ∅ → raw c ≤ 0)
    (hHaar : ∀ k ≤ 10, ∀ c, c.selected.Nonempty → c.FrontierWithin region k →
      raw c ≤ startingHaarBound c (checkerboardSevenBlack hEven phase)) :
    let error := checkerboardMarginNormalizedError region 512 raw
    (∀ k ≤ 10, ∀ c, c.BlackStar (checkerboardSevenBlack hEven phase) →
      error k c ≤ (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ)) ∧
    (∀ k ≤ 10, ∀ c (z : Vₛ) (shape turns : Fin 4),
      c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      error k c ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) := by
  classical
  let onMargin (k : ℕ) (c : Cut Gₛ) : ℝ := if c.FrontierWithin region k then raw c else 0
  have hZero' (k : ℕ) (_ : k ≤ 10) (c : Cut Gₛ) (hc : c.selected = ∅) : onMargin k c ≤ 0 := by
    by_cases hm : c.FrontierWithin region k
    · simpa only [onMargin, ite_eq_left hm] using hZero c hc
    · simp [onMargin, hm]
  have hHaar' (k : ℕ) (hk : k ≤ 10) (c : Cut Gₛ) (hc : c.selected.Nonempty) :
      onMargin k c ≤ startingHaarBound c (checkerboardSevenBlack hEven phase) := by
    by_cases hm : c.FrontierWithin region k
    · simpa only [onMargin, ite_eq_left hm] using hHaar k hk c hc hm
    · simp only [onMargin, ite_eq_right hm, startingHaarBound]
      exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun x _ ↦
        by exact_mod_cast endpointHaar_nonneg c (checkerboardSevenBlack hEven phase) x)
  have hEq (k : ℕ) (c : Cut Gₛ) :
      checkerboardMarginNormalizedError region 512 raw k c = onMargin k c / checkerboardStartingScale k := by
    by_cases hm : c.FrontierWithin region k <;>
      simp [checkerboardMarginNormalizedError, onMargin, checkerboardStartingScale, hm]
  obtain ⟨hGeneral, hStar⟩ := starTorus_normalizedStartingPrices hL hEven phase onMargin hZero' hHaar'
  refine ⟨fun k hk c hc ↦ ?_, fun k hk c z shape turns hc ↦ ?_⟩
  · rw [hEq k c]
    exact hGeneral k hk c hc
  · rw [hEq k c]
    exact hStar k hk c z shape turns hc

/-- A local estimate for the original cut and its true children yields
the normalized one-deletion hypothesis on every cut. The analytic
estimate is called only when the selected endpoints and the root's fresh
neighbors are in the common region. -/
theorem starTorus_normalized_step_of_local (hL : 3 ≤ L) (region : Finset Vₛ)
    (C : ℝ) (hC : 0 < C) (black : Vₛ → Bool) (raw : Cut Gₛ → ℝ)
    (hNonneg : ∀ c, 0 ≤ raw c)
    (hLocal : ∀ (c : Cut Gₛ) (x : Vₛ) (kind : PlanarDeletionKind),
      x ∈ c.selected.image Prod.fst → x ∈ region → c.freshNeighbors x ⊆ region →
      (∀ e ∈ c.selected, e.1 ∈ region) →
      (match kind with
       | .detached => c.freshNeighbors x = ∅
       | .signed => (c.freshNeighbors x).Nonempty ∧ spectators c x = ∅
       | .mixed => (c.freshNeighbors x).Nonempty) →
      raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c black x kind
        (fun J ↦ raw (starTorusWitnessChild c x J true))
        (fun J ↦ raw (starTorusWitnessChild c x J false)))
    (k : ℕ) (c : Cut Gₛ) (x : Vₛ) (kind : PlanarDeletionKind)
    (hx : x ∈ c.selected.image Prod.fst)
    (hKind : match kind with
       | .detached => c.freshNeighbors x = ∅
       | .signed => (c.freshNeighbors x).Nonempty ∧ spectators c x = ∅
       | .mixed => (c.freshNeighbors x).Nonempty) :
    checkerboardMarginNormalizedError region C raw (k + 1) c ≤ discountedDeletionCharge c black x kind
      (fun J ↦ checkerboardMarginNormalizedError region C raw k (starTorusWitnessChild c x J true))
      (fun J ↦ checkerboardMarginNormalizedError region C raw k (starTorusWitnessChild c x J false)) := by
  classical
  have hSelectedEdge : ∃ z, (x, z) ∈ c.selected := by
    obtain ⟨⟨y, z⟩, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨z, hy⟩
  have hSelected : 0 < (c.profile x).1 := by
    obtain ⟨z, hz⟩ := hSelectedEdge
    exact Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hz⟩
  have hDegree : (torusGraph L L).degree x ≤ 4 := by
    change ((torusGraph L L).neighborFinset x).card ≤ 4
    rw [starTorus_neighborFinset hL x]
    exact Finset.card_image_le.trans (by simp)
  by_cases hMargin : c.FrontierWithin region (k + 1)
  · have hChild (J : Inputs c x) (keep : Bool) :
        (starTorusWitnessChild c x J keep).FrontierWithin region k := by
      unfold starTorusWitnessChild
      exact hMargin.eraseRoot hSelected _ _ keep
    have hEndpoints (e : Vₛ × Vₛ) (he : e ∈ c.selected) : e.1 ∈ region :=
      (Cut.frontierWithin_iff c region (k + 1)).mp hMargin e he e.1 (by simp)
    simp only [checkerboardMarginNormalizedError_of_margin _ _ _ _ _ hMargin,
      checkerboardMarginNormalizedError_of_margin _ _ _ _ _ (hChild _ _)]
    exact normalizedDeletionCharge_le_of_step c black x kind _ _ (raw c) C k hC
      (hLocal c x kind hx (hMargin.root_mem hSelected) (hMargin.fresh_subset hSelected) hEndpoints hKind)
  · rw [checkerboardMarginNormalizedError, ite_eq_right hMargin]
    exact discountedDeletionCharge_nonneg c black x kind _ _ hSelectedEdge hDegree
      (fun J ↦ checkerboardMarginNormalizedError_nonneg region C hC.le raw k _ (hNonneg _))
      (fun J ↦ checkerboardMarginNormalizedError_nonneg region C hC.le raw k _ (hNonneg _))

end Torus

end PEPSProofs.ReadoutBorn.CheckerboardStar
