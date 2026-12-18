import PEPSProofs.CheckerboardStarPlanarWitnessSound

/-! A mixed deletion row from the compact witness is the actual torus
row, including all divisor-price pairs and the exact discount. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

private theorem pricedInputs_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (divisor price : I → ℕ) (actualDivisor : J → ℕ)
    (hDivisor : ∀ i, actualDivisor (e i) = divisor i) :
    pricedInputs actualDivisor (price ∘ e.symm) = pricedInputs divisor price := by
  have hUniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset J) := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_map.mpr ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩
  unfold pricedInputs
  rw [← hUniv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ Prod.ext (hDivisor i) (congrArg price (e.symm_apply_apply i))

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

/-- All matrix or scalar divisor-price pairs used by the cut are the
ones computed from the compact planar summary. -/
theorem starTorus_planarPricedInputs_eq {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : StarPoint) (hx : inOffsetBox r x)
    (price : Finset StarPoint → ℕ) :
    let e := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx
    pricedInputs (inputDivisor c (starTorusChart root turns x)) (fun J ↦ price (e.symm J).val) =
      (PlanarCutSummary.ofEdges R E).priceInputs x price := by
  intro e
  rw [PlanarCutSummary.priceInputs_eq]
  exact pricedInputs_reindex e (starPlanarInputDivisor R x) (fun J ↦ price J.val) _
    (starTorus_checkerInputDivisor_transport hL root turns c R hRemoved hR x hx)

/-- Transport the whole mixed integer row before applying its discount.
The matrix and scalar prices are selected with the same chart. -/
theorem starTorus_planarMixedTerminalRow_eq {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : StarPoint → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (x : StarPoint) (hx : inOffsetBox r x) (hEndpoint : x ∈ E.image Prod.fst)
    (matrix scalar : Finset StarPoint → ℕ) :
    let y := starTorusChart root turns x
    let e := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx
    let o := (c.profile y).1
    let t := (c.profile y).2
    let b := torusBlack y
    TerminalRow.mixed (roundUp (matrixPrice b o t)) (roundUp (scalarPrice b o t))
      (roundUp (crossPrice b o t)) (spectatorUpper c torusBlack y)
      (pricedInputs (inputDivisor c y) (fun J ↦ matrix (e.symm J).val))
      (pricedInputs (inputDivisor c y) (fun J ↦ scalar (e.symm J).val)) =
        (PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .mixed matrix scalar := by
  intro y e o t b
  have hProfile := starTorus_profile_transport hL root turns x hx c R E hRemoved hSelected hR hE
  have hProfileAt : c.profile y = (PlanarCutSummary.ofEdges R E).profile x := by
    dsimp only [y]
    rw [hProfile, PlanarCutSummary.profile_ofEdges R E x hLegal]
  have hColor : torusBlack y = planarBlack x := hBlack x hEndpoint
  have hSpectator : spectatorUpper c torusBlack y =
      (PlanarCutSummary.ofEdges R E).spectatorUpper planarBlack x := by
    rw [PlanarCutSummary.spectatorUpper_ofEdges R E planarBlack x hLegal]
    exact starTorus_spectatorUpper_transport hL root turns c R E hRemoved hSelected hR hE
      torusBlack planarBlack hBlack x hx
  have hPrices (price : Finset StarPoint → ℕ) :
      pricedInputs (inputDivisor c y) (fun J ↦ price (e.symm J).val) =
        (PlanarCutSummary.ofEdges R E).priceInputs x price :=
    starTorus_planarPricedInputs_eq hL root turns c R E hRemoved hR x hx price
  dsimp only [o, t, b]
  rw [hProfileAt, hColor, hSpectator, hPrices matrix, hPrices scalar]
  rfl

/-- The real one-step mixed charge at the distance-induction rate is
at most the exact discounted upper value in the planar witness. -/
theorem starTorus_planarMixedTerminalRow_chargeAt_le {r : ℕ} (hL : 2 * (r + 1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ edge ∈ E, inOffsetBox r edge.1 ∧ inOffsetBox r edge.2)
    (hLegal : ∀ edge ∈ E, edge.2 ∈ starPlanarNeighbors edge.1 ∧ edge.2 ∈ R)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : StarPoint → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (x : StarPoint) (hx : inOffsetBox r x) (hEndpoint : x ∈ E.image Prod.fst)
    (matrix scalar : Finset StarPoint → ℕ) (v u : Inputs c (starTorusChart root turns x) → ℝ)
    (hV : ∀ J, 0 ≤ v J) (hU : ∀ J, 0 ≤ u J)
    (hMatrix : ∀ J, v J ≤ realGrid (matrix ((starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx).symm J).val))
    (hScalar : ∀ J, u J ≤ realGrid (scalar ((starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx).symm J).val)) :
    let y := starTorusChart root turns x
    let o := (c.profile y).1
    let t := (c.profile y).2
    let b := torusBlack y
    let X := ∑ J, v J / (inputDivisor c y J : ℝ)
    let Y := (∏ z ∈ spectators c y, (endpointHaar c torusBlack z : ℝ)) * ∑ J, u J / (inputDivisor c y J : ℝ)
    ((matrixPrice b o t : ℝ) * X + (scalarPrice b o t : ℝ) * Y +
      (crossPrice b o t : ℝ) * Real.sqrt (X * Y)) / ((99999 : ℝ) / 100000) ≤
      realGrid (((PlanarCutSummary.ofEdges R E).deletionRow planarBlack x .mixed matrix scalar).chargeAt
        99999 100000) := by
  let e := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx
  have hBound := cutTerminalRow_mixed_chargeAt_le c torusBlack (starTorusChart root turns x)
    (fun J ↦ matrix (e.symm J).val) (fun J ↦ scalar (e.symm J).val) v u hV hU hMatrix hScalar
    (numerator := 99999) (denominator := 100000) (by decide) (by decide)
  have hRow := starTorus_planarMixedTerminalRow_eq hL root turns c R E hRemoved hSelected hR hE hLegal
    torusBlack planarBlack hBlack x hx hEndpoint matrix scalar
  dsimp only at hRow
  dsimp only [e] at hBound
  have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
      TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  have hProfile :
      @Cut.profile (TorusVertex L L) _
        (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
        _ _ c (starTorusChart root turns x) = c.profile (starTorusChart root turns x) := by
    rw [hDec]
  rwa [hProfile, hRow] at hBound

end PEPSProofs.ReadoutBorn.CheckerboardStar
