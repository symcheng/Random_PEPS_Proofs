import PEPSProofs.CheckerboardStarPlanarWitnessMixed

/-! The signed and detached branches of an actual torus deletion have
the same integer rows as the compact planar witness. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

private theorem realGrid_linearTerminal_chargeAt_le (row : TerminalRow) (tariff price : ℕ)
    (hRow : row.undiscountedCharge = mulUpper tariff price) {A X : ℝ}
    (hTariff : A ≤ realGrid tariff) (hX₀ : 0 ≤ X) (hX : X ≤ realGrid price) :
    A * X / ((99999 : ℝ) / 100000) ≤ realGrid (row.chargeAt 99999 100000) := by
  have hMul : A * X ≤ realGrid row.undiscountedCharge := by
    rw [hRow]
    exact (mul_le_mul hTariff hX hX₀ (realGrid_nonneg tariff)).trans (realGrid_mul_le tariff price)
  exact (div_le_div_of_nonneg_right hMul (by norm_num)).trans
    (row.realGrid_chargeAt_le (by decide) (by decide))

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

/-- The signed branch has actual fresh inputs and an empty actual
spectator set whenever the compact witness has these properties. -/
theorem starTorus_planarSignedGeometry {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : StarPoint) (hx : inOffsetBox r x)
    (hFresh : ((PlanarCutSummary.ofEdges R E).fresh x).Nonempty)
    (hSpectators : (PlanarCutSummary.ofEdges R E).spectators x = ∅) :
    (c.freshNeighbors (starTorusChart root turns x)).Nonempty ∧
      spectators c (starTorusChart root turns x) = ∅ := by
  refine ⟨?_, ?_⟩
  · rw [starTorus_fresh_transport hL root turns x hx c R hRemoved hR]
    exact hFresh.image _
  · have hEndpoints : c.selected.image Prod.fst =
        (PlanarCutSummary.ofEdges R E).endpoints.image (starTorusChart root turns) := by
      rw [hSelected, PlanarCutSummary.endpoints_ofEdges, Finset.image_image, Finset.image_image]
      rfl
    have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
        TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
    rw [spectators, hDec, hEndpoints]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hpx : p = x := by
      by_contra hpNe
      have h : p ∈ (PlanarCutSummary.ofEdges R E).spectators x :=
        Finset.mem_erase.mpr ⟨hpNe, hp⟩
      rw [hSpectators] at h
      exact Finset.notMem_empty _ h
    exact hne (congrArg (starTorusChart root turns) hpx)

/-- For a detached root the actual fresh set is empty. The sole subset
is empty and its input factor has divisor one. -/
theorem starTorus_planarDetachedGeometry {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : StarPoint) (hx : inOffsetBox r x)
    (hFresh : (PlanarCutSummary.ofEdges R E).fresh x = ∅) :
    let y := starTorusChart root turns x
    c.freshNeighbors y = ∅ ∧ ∀ J : Inputs c y, J.val = ∅ ∧ inputDivisor c y J = 1 := by
  intro y
  have hActual : c.freshNeighbors y = ∅ := by
    change c.freshNeighbors (starTorusChart root turns x) = ∅
    rw [starTorus_fresh_transport hL root turns x hx c R hRemoved hR]
    change ((PlanarCutSummary.ofEdges R E).fresh x).image _ = ∅
    rw [hFresh, Finset.image_empty]
  have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
      TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  have hActualOrdered :
      @Cut.freshNeighbors (TorusVertex L L) _
        (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
        _ _ c y = ∅ := by rw [hDec, hActual]
  refine ⟨hActual, fun J ↦ ⟨?_, ?_⟩⟩
  · have hSubset := Finset.mem_powerset.mp J.property
    exact Finset.subset_empty.mp (hSubset.trans (by rw [hActualOrdered]))
  · simp only [inputDivisor, hActualOrdered, Finset.card_empty, Nat.zero_sub, pow_zero]

omit [LinearOrder (TorusVertex L L)] in
private theorem starTorus_linearProfile_eq {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (x : StarPoint) (hx : inOffsetBox r x) :
    c.profile (starTorusChart root turns x) = (PlanarCutSummary.ofEdges R E).profile x :=
  (starTorus_profile_transport hL root turns x hx c R E hRemoved hSelected hR hE).trans
    (PlanarCutSummary.profile_ofEdges R E x hLegal).symm

/-- Transport the rounded signed tariff and all its divisor-price pairs. -/
theorem starTorus_planarSignedTerminalRow_eq {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : StarPoint → Bool)
    (x : StarPoint) (hx : inOffsetBox r x) (hColor : torusBlack (starTorusChart root turns x) = planarBlack x)
    (matrix scalar : Finset StarPoint → ℕ) :
    let y := starTorusChart root turns x
    let e := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx
    TerminalRow.signed (roundUp (signedPrice (torusBlack y) (c.profile y).1 (c.profile y).2))
      (pricedInputs (inputDivisor c y) (fun J ↦ matrix (e.symm J).val)) =
        (PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .signed matrix scalar := by
  dsimp only
  rw [starTorus_linearProfile_eq hL root turns c R E hRemoved hSelected hR hE hLegal x hx, hColor,
    starTorus_planarPricedInputs_eq hL root turns c R E hRemoved hR x hx matrix]
  rfl

omit [LinearOrder (TorusVertex L L)] in
/-- Transport the rounded detached tariff and the sole child price. -/
theorem starTorus_planarDetachedTerminalRow_eq {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : StarPoint → Bool)
    (x : StarPoint) (hx : inOffsetBox r x) (hColor : torusBlack (starTorusChart root turns x) = planarBlack x)
    (matrix scalar : Finset StarPoint → ℕ) :
    let y := starTorusChart root turns x
    TerminalRow.detached (roundUp (detached (torusBlack y) (c.profile y).1 (c.profile y).2)) (matrix ∅) =
      (PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .detached matrix scalar := by
  dsimp only
  rw [starTorus_linearProfile_eq hL root turns c R E hRemoved hSelected hR hE hLegal x hx, hColor]
  rfl

/-- For a valid signed geometry, the actual real cost is bounded by the
witness row at the exact distance-induction discount. -/
theorem starTorus_planarSignedTerminalRow_chargeAt_le {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : StarPoint → Bool)
    (x : StarPoint) (hx : inOffsetBox r x) (hColor : torusBlack (starTorusChart root turns x) = planarBlack x)
    (hFresh : ((PlanarCutSummary.ofEdges R E).fresh x).Nonempty)
    (hSpectators : (PlanarCutSummary.ofEdges R E).spectators x = ∅)
    (matrix scalar : Finset StarPoint → ℕ) (v : Inputs c (starTorusChart root turns x) → ℝ)
    (hV : ∀ J, 0 ≤ v J)
    (hMatrix : ∀ J, v J ≤ realGrid (matrix ((starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx).symm J).val)) :
    let y := starTorusChart root turns x
    let X := ∑ J, v J / (inputDivisor c y J : ℝ)
    (c.freshNeighbors y).Nonempty ∧ spectators c y = ∅ ∧
      (signedPrice (torusBlack y) (c.profile y).1 (c.profile y).2 : ℝ) * X /
          ((99999 : ℝ) / 100000) ≤
        realGrid (((PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .signed matrix scalar).chargeAt
          99999 100000) := by
  obtain ⟨hActualFresh, hActualSpectators⟩ :=
    starTorus_planarSignedGeometry hL root turns c R E hRemoved hSelected hR x hx hFresh hSpectators
  refine ⟨hActualFresh, hActualSpectators, ?_⟩
  let y := starTorusChart root turns x
  let e := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx
  let price (J : Inputs c y) := matrix (e.symm J).val
  let a := roundUp (signedPrice (torusBlack y) (c.profile y).1 (c.profile y).2)
  have hRow := starTorus_planarSignedTerminalRow_eq hL root turns c R E hRemoved hSelected hR hE hLegal
    torusBlack planarBlack x hx hColor matrix scalar
  have hRow' : TerminalRow.signed a (pricedInputs (inputDivisor c y) price) =
      (PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .signed matrix scalar := hRow
  rw [← hRow']
  have hV₀ : 0 ≤ ∑ J, v J / (inputDivisor c y J : ℝ) :=
    Finset.sum_nonneg fun J _ ↦ div_nonneg (hV J) (Nat.cast_nonneg _)
  have hDivisor (J : Inputs c y) : 0 < inputDivisor c y J :=
    pow_pos (by decide : (0 : ℕ) < 6) _
  exact realGrid_linearTerminal_chargeAt_le (.signed a (pricedInputs (inputDivisor c y) price))
    a (childSumUpper (inputDivisor c y) price)
    (by simp only [TerminalRow.undiscountedCharge, pricedInputSum_eq]) (realGrid_roundUp_ge _)
    hV₀ (realGrid_childSum_le (inputDivisor c y) price hDivisor v hMatrix)

/-- For a detached root only the child with empty input contributes. Its
real cost is bounded by the witness row at the exact discount. -/
theorem starTorus_planarDetachedTerminalRow_chargeAt_le {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : StarPoint → Bool)
    (x : StarPoint) (hx : inOffsetBox r x) (hColor : torusBlack (starTorusChart root turns x) = planarBlack x)
    (hFresh : (PlanarCutSummary.ofEdges R E).fresh x = ∅)
    (matrix scalar : Finset StarPoint → ℕ) (v : ℝ) (hV : 0 ≤ v) (hMatrix : v ≤ realGrid (matrix ∅)) :
    let y := starTorusChart root turns x
    c.freshNeighbors y = ∅ ∧ (∀ J : Inputs c y, J.val = ∅ ∧ inputDivisor c y J = 1) ∧
      (detached (torusBlack y) (c.profile y).1 (c.profile y).2 : ℝ) * v /
          ((99999 : ℝ) / 100000) ≤
        realGrid (((PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .detached matrix scalar).chargeAt
          99999 100000) := by
  obtain ⟨hActualFresh, hInputs⟩ := starTorus_planarDetachedGeometry hL root turns c R E hRemoved hR x hx hFresh
  refine ⟨hActualFresh, hInputs, ?_⟩
  have hRow := starTorus_planarDetachedTerminalRow_eq hL root turns c R E hRemoved hSelected hR hE hLegal
    torusBlack planarBlack x hx hColor matrix scalar
  dsimp only at hRow
  rw [← hRow]
  exact realGrid_linearTerminal_chargeAt_le _ _ _ rfl (realGrid_roundUp_ge _) hV hMatrix

end PEPSProofs.ReadoutBorn.CheckerboardStar
