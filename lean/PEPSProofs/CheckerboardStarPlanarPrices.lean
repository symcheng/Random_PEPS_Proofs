import PEPSProofs.CheckerboardStarPlanarCheck

/-! The planar witness and the actual torus cut use identical integer
prices, including the order of individually rounded spectator factors. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- Count distinct black frontier endpoints in the planar witness. -/
def starPlanarBlackCount (E : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (black : ℤ × ℤ → Bool) : ℕ :=
  ((E.image Prod.fst).filter fun p ↦ black p = true).card

/-- The planar general-stop rule, with the checker order of rounded weights. -/
def starPlanarGeneralStopUpper (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (black : ℤ × ℤ → Bool) : ℕ :=
  if E = ∅ then 0 else
    sortedProductUpper (roundUp (mixedFactor (starPlanarBlackCount E black)))
      ((starPlanarWeightPrices R E black).map roundUp)

/-- Each planar spectator supplies one upward-rounded Haar factor. -/
def starPlanarSpectatorPrices (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (black : ℤ × ℤ → Bool) (x : ℤ × ℤ) : Multiset ℕ :=
  ((E.image Prod.fst).erase x).val.map fun y ↦
    roundUp (haar (black y) (starPlanarProfile R E y).1 (starPlanarProfile R E y).2)

/-- The exact rounded spectator product in ascending order. -/
def starPlanarSpectatorUpper (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (black : ℤ × ℤ → Bool) (x : ℤ × ℤ) : ℕ :=
  sortedProductUpper grid (starPlanarSpectatorPrices R E black x)

/-- The local tariff determined by the planar root's color and two leg
counts. Applying `roundUp` to its fields yields the integer deletion row. -/
def starPlanarDeletionTariff (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (black : ℤ × ℤ → Bool) (x : ℤ × ℤ) : Tariff :=
  rationalTariff (black x) (starPlanarProfile R E x).1 (starPlanarProfile R E x).2

private theorem starPlanar_endpoint_inBox {r : ℕ} (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2) (p : ℤ × ℤ) (hp : p ∈ E.image Prod.fst) :
    inOffsetBox r p := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  exact (hE e he).1

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

omit [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_endpoints_from_planar (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns)) :
    c.selected.image Prod.fst = (E.image Prod.fst).image (starTorusChart root turns) := by
  rw [hSelected, Finset.image_image, Finset.image_image]
  rfl

omit [DecidableRel (torusGraph L L).Adj] in
/-- A black common-parent star has one selected edge for each black
endpoint in the planar representation. -/
theorem starTorus_blackCount_transport {r : ℕ} (hL : 2*r < L) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (hStar : c.BlackStar torusBlack) :
    (c.blackSelected torusBlack).card = starPlanarBlackCount E planarBlack := by
  rw [← blackSelected_card_eq_endpoints c torusBlack hStar, starTorus_endpoints_from_planar root turns c E hSelected,
    Finset.filter_image]
  have hFilter : ((E.image Prod.fst).filter fun p ↦ torusBlack (starTorusChart root turns p) = true) =
      (E.image Prod.fst).filter fun p ↦ planarBlack p = true := by
    apply Finset.filter_congr
    intro p hp
    rw [hBlack p hp]
  rw [hFilter, Finset.card_image_of_injOn]
  · rfl
  · intro x hx y hy hEq
    exact starTorusChart_injOn hL root turns (starPlanar_endpoint_inBox E hE x (Finset.mem_filter.mp hx).1)
      (starPlanar_endpoint_inBox E hE y (Finset.mem_filter.mp hy).1) hEq

/-- The general integer stop evaluator is unchanged by the torus chart. -/
theorem starTorus_generalStopUpper_transport {r : ℕ} (hL : 2*r+3 ≤ L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (hStar : c.BlackStar torusBlack) :
    generalStopUpper c torusBlack = starPlanarGeneralStopUpper R E planarBlack := by
  have hBlackCount := starTorus_blackCount_transport (r := r) (by omega) root turns c E hSelected
    hE torusBlack planarBlack hBlack hStar
  have hPrice := starTorus_weightPrices_transport hL root turns c R E hRemoved hSelected hR hE
    torusBlack planarBlack hBlack
  unfold generalStopUpper starPlanarGeneralStopUpper
  simp only [hBlackCount, hPrice, hSelected, Finset.image_eq_empty]

/-- The unrounded tariff row itself is transported, hence so is each
individually rounded deletion coefficient. -/
theorem starTorus_deletionTariff_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool) (x : ℤ × ℤ)
    (hx : inOffsetBox r x) (hBlack : torusBlack (starTorusChart root turns x) = planarBlack x) :
    rationalTariff (torusBlack (starTorusChart root turns x))
      (c.profile (starTorusChart root turns x)).1 (c.profile (starTorusChart root turns x)).2 =
      starPlanarDeletionTariff R E planarBlack x := by
  rw [starPlanarDeletionTariff, hBlack,
    starTorus_profile_transport hL root turns x hx c R E hRemoved hSelected hR hE]

section Spectators

variable [LinearOrder (TorusVertex L L)]

/-- The individually rounded Haar factors agree before sorting. -/
theorem starTorus_spectatorPrices_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (x : ℤ × ℤ) (hx : inOffsetBox r x) :
    (spectators c (starTorusChart root turns x)).val.map (fun y ↦ roundUp (endpointHaar c torusBlack y)) =
      starPlanarSpectatorPrices R E planarBlack x := by
  let f := starTorusChart root turns
  let P := E.image Prod.fst
  have hInj (p q : ℤ × ℤ) (hp : inOffsetBox r p) (hq : inOffsetBox r q) (he : f p = f q) : p = q :=
    starTorusChart_injOn (by omega) root turns hp hq he
  have hBox (p : ℤ × ℤ) (hp : p ∈ P) : inOffsetBox r p := starPlanar_endpoint_inBox E hE p hp
  have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
      TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  have hSpectators : spectators c (f x) = (P.erase x).image f := by
    rw [spectators, hDec, starTorus_endpoints_from_planar root turns c E hSelected]
    ext y
    constructor
    · intro hy
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg f h),hp⟩,rfl⟩
    · intro hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpNe,hp⟩ := Finset.mem_erase.mp hp
      exact Finset.mem_erase.mpr ⟨fun h ↦ hpNe (hInj p x (hBox p hp) hx h),Finset.mem_image_of_mem _ hp⟩
  have hInjErase : Set.InjOn f (P.erase x : Set (ℤ × ℤ)) := fun a ha b hb he ↦
    hInj a b (hBox a (Finset.mem_erase.mp ha).2) (hBox b (Finset.mem_erase.mp hb).2) he
  rw [hSpectators, Finset.image_val_of_injOn hInjErase, Multiset.map_map, starPlanarSpectatorPrices]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  have hp' := (Finset.mem_erase.mp hp).2
  dsimp only [Function.comp_def, endpointHaar]
  rw [hDec]
  change roundUp (haar (torusBlack (starTorusChart root turns p))
    (c.profile (starTorusChart root turns p)).1 (c.profile (starTorusChart root turns p)).2) = _
  rw [hBlack p hp',
    starTorus_profile_transport hL root turns p (hBox p hp') c R E hRemoved hSelected hR hE]

/-- The exact sorted list of individually rounded Haar factors is identical
on the torus and in the planar witness. -/
theorem starTorus_spectatorSorted_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (x : ℤ × ℤ) (hx : inOffsetBox r x) :
    (((spectators c (starTorusChart root turns x)).sort).map
      fun y ↦ roundUp (endpointHaar c torusBlack y)).mergeSort =
      (starPlanarSpectatorPrices R E planarBlack x).sort := by
  have hPrices := starTorus_spectatorPrices_transport hL root turns c R E hRemoved hSelected hR hE
    torusBlack planarBlack hBlack x hx
  rw [← hPrices]
  simp only [Finset.sort, ← Multiset.coe_sort, ← Multiset.map_coe, Multiset.sort_eq]

/-- The integer spectator product, including the order of multiplication
and each intermediate upward rounding, is unchanged. -/
theorem starTorus_spectatorUpper_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (x : ℤ × ℤ) (hx : inOffsetBox r x) :
    spectatorUpper c torusBlack (starTorusChart root turns x) = starPlanarSpectatorUpper R E planarBlack x := by
  unfold spectatorUpper starPlanarSpectatorUpper sortedProductUpper
  rw [starTorus_spectatorSorted_transport hL root turns c R E hRemoved hSelected hR hE
    torusBlack planarBlack hBlack x hx]

end Spectators

/-- Both planar deletion sums index all subsets of the same fresh sites. -/
abbrev StarPlanarInputs (R : Finset (ℤ × ℤ)) (x : ℤ × ℤ) := ↥((starPlanarFresh R x).powerset)

/-- The inverse of the leg-choice weight in the integer checker. -/
def starPlanarInputDivisor (R : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (K : StarPlanarInputs R x) : ℕ :=
  6 ^ ((starPlanarFresh R x).card - K.val.card)

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_freshChart_injOn {r : ℕ} (hL : 2*(r+1) < L) (root : TorusVertex L L)
    (turns : Fin 4) (R : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (hx : inOffsetBox r x) :
    Set.InjOn (starTorusChart root turns) (starPlanarFresh R x : Set (ℤ × ℤ)) := by
  intro p hp q hq he
  have hp' := starPlanarNeighbors_inOffsetBox hx (Finset.mem_sdiff.mp hp).1
  have hq' := starPlanarNeighbors_inOffsetBox hx (Finset.mem_sdiff.mp hq).1
  exact starTorusChart_injOn hL root turns hp' hq' he

/-- The chart bijects all planar input subsets with the actual torus
input subsets, with the chosen set mapped by the chart. -/
noncomputable def starTorus_planarInputEquiv {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x) :
    StarPlanarInputs R x ≃ ↥((c.freshNeighbors (starTorusChart root turns x)).powerset) := by
  let f := starTorusChart root turns
  have hFresh := starTorus_fresh_transport hL root turns x hx c R hRemoved hR
  have hInj := starTorus_freshChart_injOn hL root turns R x hx
  refine Equiv.ofBijective (fun K ↦ ⟨K.val.image f, Finset.mem_powerset.mpr ?_⟩) ⟨?_,?_⟩
  · rw [hFresh]
    exact Finset.image_subset_image (Finset.mem_powerset.mp K.prop)
  · intro K J he
    apply Subtype.ext
    exact (Finset.image_eq_image_iff_of_injOn hInj (Finset.mem_powerset.mp K.prop)
      (Finset.mem_powerset.mp J.prop)).mp (congrArg Subtype.val he)
  · intro J
    have hSub : J.val ⊆ (starPlanarFresh R x).image f := by
      rw [← hFresh]
      exact Finset.mem_powerset.mp J.prop
    obtain ⟨K,hK,hImage⟩ := Finset.subset_image_iff.mp hSub
    exact ⟨⟨K,Finset.mem_powerset.mpr hK⟩,Subtype.ext hImage⟩

@[simp] theorem starTorus_planarInputEquiv_val {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x) (K : StarPlanarInputs R x) :
    (starTorus_planarInputEquiv hL root turns c R hRemoved hR x hx K).val =
      K.val.image (starTorusChart root turns) := rfl

/-- Each corresponding child uses the same integer divisor, including the
empty subset. -/
theorem starTorus_planarInputDivisor_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x) (K : StarPlanarInputs R x) :
    6 ^ ((c.freshNeighbors (starTorusChart root turns x)).card -
      (starTorus_planarInputEquiv hL root turns c R hRemoved hR x hx K).val.card) =
      starPlanarInputDivisor R x K := by
  have hFresh := starTorus_fresh_transport hL root turns x hx c R hRemoved hR
  have hInj := starTorus_freshChart_injOn hL root turns R x hx
  have hWhole : (c.freshNeighbors (starTorusChart root turns x)).card =
      (starPlanarFresh R x).card := by
    rw [hFresh, Finset.card_image_of_injOn hInj]
  have hK : K.val ⊆ starPlanarFresh R x := Finset.mem_powerset.mp K.prop
  have hChild : (K.val.image (starTorusChart root turns)).card = K.val.card :=
    Finset.card_image_of_injOn fun a ha b hb hEq ↦ hInj (hK ha) (hK hb) hEq
  simp only [starTorus_planarInputEquiv_val, hWhole, hChild, starPlanarInputDivisor]

/-- The entire rounded child sum is unchanged under the input-subset
bijection whenever the individual prices match. -/
theorem starTorus_planarChildSumUpper_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (price : StarPlanarInputs R x → ℕ) :
    let equiv := starTorus_planarInputEquiv hL root turns c R hRemoved hR x hx
    childSumUpper (fun J ↦ 6 ^ ((c.freshNeighbors (starTorusChart root turns x)).card - J.val.card))
      (price ∘ equiv.symm) = childSumUpper (starPlanarInputDivisor R x) price := by
  intro equiv
  unfold childSumUpper
  refine Fintype.sum_equiv equiv.symm _ _ fun J ↦ ?_
  have h := starTorus_planarInputDivisor_transport hL root turns c R hRemoved hR x hx (equiv.symm J)
  change 6 ^ ((c.freshNeighbors (starTorusChart root turns x)).card - (equiv (equiv.symm J)).val.card) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (divUpper (price (equiv.symm J))) h

/-- The complete integer mixed deletion row on the planar cut. -/
def starPlanarMixedChargeUpper (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (black : ℤ × ℤ → Bool) (x : ℤ × ℤ) (matrix scalar : StarPlanarInputs R x → ℕ) : ℕ :=
  let tariff := starPlanarDeletionTariff R E black x
  mixedChargeUpper (roundUp tariff.matrix) (roundUp tariff.scalar) (roundUp tariff.cross)
    (childSumUpper (starPlanarInputDivisor R x) matrix)
    (mulUpper (starPlanarSpectatorUpper R E black x) (childSumUpper (starPlanarInputDivisor R x) scalar))

section MixedRow

variable [LinearOrder (TorusVertex L L)]

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_orderedDecEq :
    @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
      TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _

private theorem starTorus_orderedFresh (c : Cut (torusGraph L L)) (x : TorusVertex L L) :
    @Cut.freshNeighbors (TorusVertex L L) _
      (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
      _ _ c x = c.freshNeighbors x := by
  rw [starTorus_orderedDecEq]

private def starTorus_orderedInputsEquiv (c : Cut (torusGraph L L)) (x : TorusVertex L L) :
    ↥((c.freshNeighbors x).powerset) ≃ Inputs c x :=
  Equiv.subtypeEquivRight fun J ↦ Iff.of_eq (congrArg
    (fun S : Finset (TorusVertex L L) ↦ J ∈ S.powerset) (starTorus_orderedFresh c x).symm)

/-- The input-subset bijection in the ordered interface of the integer
deletion row. -/
noncomputable def starTorus_checkerInputEquiv {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x) :
    StarPlanarInputs R x ≃ Inputs c (starTorusChart root turns x) :=
  (starTorus_planarInputEquiv hL root turns c R hRemoved hR x hx).trans
    (starTorus_orderedInputsEquiv c (starTorusChart root turns x))

@[simp] theorem starTorus_checkerInputEquiv_val {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x) (K : StarPlanarInputs R x) :
    (starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx K).val =
      K.val.image (starTorusChart root turns) := rfl

theorem starTorus_checkerInputDivisor_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x) (K : StarPlanarInputs R x) :
    inputDivisor c (starTorusChart root turns x) (starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx K) =
      starPlanarInputDivisor R x K := by
  have h := starTorus_planarInputDivisor_transport hL root turns c R hRemoved hR x hx K
  change 6 ^ ((@Cut.freshNeighbors (TorusVertex L L) _
      (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
      _ _ c (starTorusChart root turns x)).card -
        (starTorus_planarInputEquiv hL root turns c R hRemoved hR x hx K).val.card) = _
  rw [starTorus_orderedFresh]
  exact h

theorem starTorus_checkerChildSumUpper_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (x : ℤ × ℤ) (hx : inOffsetBox r x)
    (price : StarPlanarInputs R x → ℕ) :
    let equiv := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hx
    childSumUpper (inputDivisor c (starTorusChart root turns x)) (price ∘ equiv.symm) =
      childSumUpper (starPlanarInputDivisor R x) price := by
  intro equiv
  unfold childSumUpper
  refine Fintype.sum_equiv equiv.symm _ _ fun J ↦ ?_
  have h := starTorus_checkerInputDivisor_transport hL root turns c R hRemoved hR x hx (equiv.symm J)
  change inputDivisor c (starTorusChart root turns x) (equiv (equiv.symm J)) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (divUpper (price (equiv.symm J))) h

/-- The rounded mixed row on an actual cut equals its planar integer
evaluation for any pair of corresponding matrix and scalar child prices. -/
theorem starTorus_mixedChargeUpper_transport {r : ℕ} (hL : 2*(r+1) < L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset (ℤ × ℤ)) (E : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (torusBlack : TorusVertex L L → Bool) (planarBlack : ℤ × ℤ → Bool)
    (hBlack : ∀ p ∈ E.image Prod.fst, torusBlack (starTorusChart root turns p) = planarBlack p)
    (x : ℤ × ℤ) (hx : x ∈ E.image Prod.fst) (matrix scalar : StarPlanarInputs R x → ℕ) :
    let hxBox := starPlanar_endpoint_inBox E hE x hx
    let equiv := starTorus_checkerInputEquiv hL root turns c R hRemoved hR x hxBox
    cutMixedChargeUpper c torusBlack (starTorusChart root turns x) (matrix ∘ equiv.symm) (scalar ∘ equiv.symm) =
      starPlanarMixedChargeUpper R E planarBlack x matrix scalar := by
  intro hxBox equiv
  have hProfile := starTorus_profile_transport hL root turns x hxBox c R E hRemoved hSelected hR hE
  have hOrderedProfile :
      @Cut.profile (TorusVertex L L) _
        (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
        _ _ c (starTorusChart root turns x) = starPlanarProfile R E x := by
    rw [starTorus_orderedDecEq, hProfile]
  have hSpectator := starTorus_spectatorUpper_transport hL root turns c R E hRemoved hSelected hR hE
    torusBlack planarBlack hBlack x hxBox
  have hM := starTorus_checkerChildSumUpper_transport hL root turns c R hRemoved hR x hxBox matrix
  have hS := starTorus_checkerChildSumUpper_transport hL root turns c R hRemoved hR x hxBox scalar
  dsimp only [cutMixedChargeUpper, starPlanarMixedChargeUpper, starPlanarDeletionTariff, rationalTariff]
  rw [hOrderedProfile, hBlack x hx, hSpectator, hM, hS]

end MixedRow

end PEPSProofs.ReadoutBorn.CheckerboardStar
