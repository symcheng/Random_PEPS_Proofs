import PEPSProofs.CheckerboardMixedSpectatorReadout
import PEPSProofs.CheckerboardStarStartingPrices
import PEPSProofs.UniformFrontierCharges

/-! Endpoint Haar price at a true Born prefix. At every black endpoint
we rotate only the virtual register, even if that site is not measured.
At white endpoints we use the full physical and virtual register. -/

open Matrix MeasureTheory
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (haarListOfFn)
open FrontierHaar FrontierTracelessBasis
open CheckerboardStar (endpointHaar startingHaarBound)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem checkerboard_starting_factor (E : Endpoint 6) (b : Bool) (t : ℕ)
    (hs : 0 < E.selected) (hb : E.bath = CheckerboardStar.physicalRows b * 6 ^ t) :
    E.factor = (CheckerboardStar.haar b E.selected t : ℝ) ∧
      E.Dim = CheckerboardStar.rows b E.selected t := by
  have hr : CheckerboardStar.rows b E.selected t = E.Dim := by
    rw [CheckerboardStar.rows, Endpoint.Dim, hb, add_comm E.selected t, pow_add, mul_assoc]
  refine ⟨?_, hr.symm⟩
  have hd : 1 ≤ E.Dim ^ 2 :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt (Nat.zero_lt_of_lt E.dim_gt_one)))
  rw [CheckerboardStar.haar, ite_eq_right hs.ne', ← hb, hr, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, Nat.cast_sub hd, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
  rfl

theorem checkerboard_starting_white_price {p : ℕ} (hp : 2 ≤ p) (c : Cut G)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (c.cutHaarEndpointAt 6 p hp v).factor ≤
      (CheckerboardStar.haar false (c.profile v.val.val).1 (c.profile v.val.val).2 : ℝ) := by
  have he (q : ℕ) (hq : 2 ≤ q) :
      (c.cutHaarEndpointAt 6 q hq v).factor =
        (UniformFrontier.haar 6 q (c.profile v.val.val).1 (c.profile v.val.val).2 : ℝ) := by
    norm_num [Cut.cutHaarEndpointAt, Endpoint.ofBasis, Endpoint.factor, Endpoint.Dim,
      UniformFrontier.haar, UniformFrontier.bathRows, UniformFrontier.allRows]
  have hs := c.selectedEndpoints_profile_pos _ v.property
  refine le_trans ?_ (checkerboard_starting_factor (c.cutHaarEndpointAt 6 2 le_rfl v) false
    (c.profile v.val.val).2 hs rfl).1.le
  rw [he, he]
  exact_mod_cast (UniformFrontier.charges_decrease (by decide : 2 ≤ 6) le_rfl hp hs
    (le_refl (c.profile v.val.val).2)).1

/-- At a measured site the physical projection commutes with any
unitary repeated on all physical slices. Elsewhere there is no constraint. -/
theorem checkerboard_starting_commute {D p : ℕ} (c : Cut G) (v : c.Remaining)
    (H : Finset V) (h : H → Fin p) (W : Matrix (c.EndpointRows v D p) (c.EndpointRows v D p) ℂ)
    (hW : v.val ∈ H → ∃ U : Matrix (c.ExposedAt v → Fin D) (c.ExposedAt v → Fin D) ℂ,
      W = (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ U) (A : SiteRows G D p) :
    bornDefectRows (c.rotatedEndpointRows v W A) H h =
      c.rotatedEndpointRows v W (bornDefectRows A H h) := by
  classical
  funext w s i
  by_cases hw : w = v.val
  · subst w
    by_cases hv : v.val ∈ H
    · obtain ⟨U, rfl⟩ := hW hv
      simp only [bornDefectRows, dite_eq_left hv, Cut.rotatedEndpointRows, Function.update_self]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_comm (s := Finset.univ (α := Fin p))]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        apply_ite (starRingEnd ℂ), map_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · simp only [bornDefectRows, Cut.rotatedEndpointRows, dite_eq_right hv, Function.update_self]
  · simp only [bornDefectRows, Cut.rotatedEndpointRows, Function.update_of_ne hw]

/-- After the trace correction the bath size occurs only in the denominator. -/
theorem checkerboard_detached_factor_eq (E : Endpoint 6) :
    E.factor * (1 - 1 / (E.Dim : ℝ)) =
      (35 : ℝ) ^ E.selected / (6 ^ E.selected * ((E.Dim : ℝ) + 1)) := by
  have hd : 1 < (E.Dim : ℝ) := by exact_mod_cast (show 1 < E.Dim from E.dim_gt_one)
  have he : 0 < (E.Dim : ℝ) ^ 2 - 1 := by nlinarith
  have hdim : (E.Dim : ℝ) = (E.bath : ℝ) * 6 ^ E.selected := by
    rw [Endpoint.Dim, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Endpoint.factor, show (6 ^ 2 - 1 : ℕ) = 35 by decide, Nat.cast_ofNat]
  field_simp
  rw [hdim]
  ring

theorem checkerboard_white_detached_le {p : ℕ} (hp : 2 ≤ p) (c : Cut G)
    (v : c.AugmentedSite c.selectedEndpoints) :
    let E := c.cutHaarEndpointAt 6 p hp v
    E.factor * (1 - 1 / (E.Dim : ℝ)) ≤
      (CheckerboardStar.detached false (c.profile v.val.val).1 (c.profile v.val.val).2 : ℝ) := by
  intro E
  let F := c.cutHaarEndpointAt 6 2 le_rfl v
  obtain ⟨hF, hdim⟩ := checkerboard_starting_factor F false (c.profile v.val.val).2
    (c.selectedEndpoints_profile_pos _ v.property) rfl
  have hsize : F.Dim ≤ E.Dim :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  have hsel : E.selected = F.selected := rfl
  rw [CheckerboardStar.detached, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, show (c.profile v.val.val).1 = F.selected from rfl, ← hdim, ← hF, checkerboard_detached_factor_eq, checkerboard_detached_factor_eq,
    hsel]
  gcongr

/-- Separate an endpoint into a discarded register and the actual
numbered rows on which the independent Haar rotation acts. -/
structure CheckerboardStartingEndpoint {D p : ℕ} [NeZero D] (hD : 1 < D)
    (hp : 2 ≤ p) (c : Cut G) (black : V → Bool)
    (v : c.AugmentedSite c.selectedEndpoints) where
  E : Endpoint D
  n : ℕ
  pack : c.EndpointRows v.val D p ≃ Fin n × Fin E.Dim
  dir : Fin ((D ^ 2 - 1) ^ (c.profile v.val.val).1) ≃ Fin ((D ^ 2 - 1) ^ E.selected)
  endpoint : E = if black v.val.val then checkerboardSharpHaarEndpointAt c hD v
    else c.cutHaarEndpointAt D p hp v
  probe : ∀ (j : c.SelectedEdge → Direction D) a b,
    c.nativeLiftedObservableAt p hp v j a b =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
        bathLift E.bath (E.observable (dir (c.selectedCoordinateNumberingAt j v)))) (pack a) (pack b)
  repeatRows : black v.val.val = true → ∀ W : Matrix (Fin E.Dim) (Fin E.Dim) ℂ,
    ∃ U : Matrix (c.ExposedAt v.val → Fin D) (c.ExposedAt v.val → Fin D) ℂ,
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ W).submatrix pack pack =
        (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ U

theorem checkerboard_starting_white {D p : ℕ} [NeZero D] (hD : 1 < D)
    (hp : 2 ≤ p) (c : Cut G) (black : V → Bool)
    (v : c.AugmentedSite c.selectedEndpoints) (hv : black v.val.val = false) :
    Nonempty (CheckerboardStartingEndpoint hD hp c black v) := by
  let E := c.cutHaarEndpointAt D p hp v
  let e := c.endpointNumberingAt D p hp v
  let f := e.trans (Equiv.uniqueProd (Fin E.Dim) (Fin 1)).symm
  refine ⟨⟨E, 1, f, Equiv.refl _, ?_, ?_, ?_⟩⟩
  · simp [hv, E]
  · intro j a b
    change _ = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * _
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  · simp [hv]

theorem checkerboard_starting_black {D p : ℕ} [NeZero D] (hD : 1 < D)
    (hp : 2 ≤ p) (c : Cut G) (black : V → Bool)
    (v : c.AugmentedSite c.selectedEndpoints) (hv : black v.val.val = true) :
    Nonempty (CheckerboardStartingEndpoint hD hp c black v) := by
  classical
  let E := checkerboardSharpHaarEndpointAt c hD v
  let e := checkerboardSharpEndpointNumbering c hD v
  let f := (Equiv.refl (Fin p)).prodCongr e
  refine ⟨⟨E, p, f, Equiv.refl _, ?_, ?_, ?_⟩⟩
  · simp [hv, E]
  · intro j a b
    rw [c.nativeLiftedObservable_apply]
    have h := checkerboardSharpNumberedProbe_native c hD v
      (c.localProductLabel v j) a.2 b.2
    refine Eq.trans ?_ (congrArg (fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) a.1 b.1 * z) h.symm)
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and, ite_mul, zero_mul, one_mul]
  · intro _ W
    exact ⟨W.submatrix e e, rfl⟩

def checkerboardStartingPlanAt {D p : ℕ} [NeZero D] (hD : 1 < D)
    (hp : 2 ≤ p) (c : Cut G) (black : V → Bool)
    (v : c.AugmentedSite c.selectedEndpoints) : CheckerboardStartingEndpoint hD hp c black v := by
  apply Classical.choice
  cases hv : black v.val.val with
  | true => exact checkerboard_starting_black hD hp c black v hv
  | false => exact checkerboard_starting_white hD hp c black v hv

abbrev CBStartRowsAt {D : ℕ} [NeZero D] (hD : 1 < D) (c : Cut G) (black : V → Bool)
    {p : ℕ} (hp : 2 ≤ p) :=
  (v : c.AugmentedSite c.selectedEndpoints) → CheckerboardStartingEndpoint hD hp c black v

abbrev CBStartRows (c : Cut G) (black : V → Bool) {p : ℕ} (hp : 2 ≤ p) :=
  CBStartRowsAt (by decide : 1 < 6) c black hp

abbrev checkerboardStartingPlanRows {p : ℕ} (hp : 2 ≤ p) (c : Cut G) (black : V → Bool) :
    CBStartRows c black hp :=
  checkerboardStartingPlanAt (by decide : 1 < 6) hp c black

abbrev CBStart (c : Cut G) (black : V → Bool) := CBStartRows c black (p := 2) le_rfl

abbrev checkerboardStartingPlan (c : Cut G) (black : V → Bool) : CBStart c black :=
  checkerboardStartingPlanRows le_rfl c black

variable {c : Cut G} {black : V → Bool} {p : ℕ} {hp : 2 ≤ p}

variable {D : ℕ} [NeZero D] {hD : 1 < D}

def cbStartFamily (P : CBStartRowsAt hD c black hp) := fun i ↦ (P (c.selectedSiteOrder i)).E

/-- Six-dimensional prices are consequences of the actual endpoint
at that dimension. No price comparison is assumed by a rotation. -/
theorem CheckerboardStartingEndpoint.six_prices {v : c.AugmentedSite c.selectedEndpoints}
    (P : CheckerboardStartingEndpoint (by decide : 1 < 6) hp c black v) :
    P.E.factor ≤ (endpointHaar c black v.val.val : ℝ) ∧
    P.E.factor * (1 - 1 / (P.E.Dim : ℝ)) ≤
      (CheckerboardStar.detached (black v.val.val) (c.profile v.val.val).1 (c.profile v.val.val).2 : ℝ) ∧
    (p = 2 → P.E.factor = (endpointHaar c black v.val.val : ℝ) ∧
      P.E.Dim = CheckerboardStar.rows (black v.val.val) (c.profile v.val.val).1 (c.profile v.val.val).2) := by
  rw [P.endpoint, endpointHaar]
  cases hv : black v.val.val with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨checkerboard_starting_white_price hp c v, checkerboard_white_detached_le hp c v, ?_⟩
    rintro rfl
    exact checkerboard_starting_factor _ false _ (c.selectedEndpoints_profile_pos _ v.property) rfl
  | true =>
    rw [ite_eq_left rfl]
    let E := checkerboardSharpHaarEndpointAt c (by decide : 1 < 6) v
    have he := checkerboard_starting_factor E true (c.profile v.val.val).2
      (c.selectedEndpoints_profile_pos _ v.property)
      (by simp [E, checkerboardSharpHaarEndpointAt, Endpoint.ofBasis, CheckerboardStar.physicalRows])
    refine ⟨he.1.le, ?_, fun _ ↦ he⟩
    rw [he.1, he.2, CheckerboardStar.detached, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    exact le_rfl

theorem cbStart_price (P : CBStart c black) :
    4 * boundaryFactor (haarListOfFn (cbStartFamily P)) = startingHaarBound c black := by
  let e : c.AugmentedSite c.selectedEndpoints ≃ c.selectedEndpoints := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun v := ⟨⟨v.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ v.property)⟩, v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [boundaryFactor, FrontierFive.Cut.haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  congr 1
  simp only [Function.comp_apply, cbStartFamily]
  rw [c.selectedSiteOrder.prod_comp (fun v ↦ (P v).E.factor)]
  simp_rw [fun v ↦ ((P v).six_prices.2.2 rfl).1]
  exact (e.prod_comp (fun v ↦ (endpointHaar c black v.val : ℝ))).trans
    (Finset.prod_coe_sort _ (fun v ↦ (endpointHaar c black v : ℝ)))

theorem cbStart_price_le (P : CBStartRows c black hp) :
    4 * boundaryFactor (haarListOfFn (cbStartFamily P)) ≤ startingHaarBound c black := by
  let Q := checkerboardStartingPlan c black
  rw [← cbStart_price Q, boundaryFactor, boundaryFactor, FrontierFive.Cut.haarListOfFn_eq,
    FrontierFive.Cut.haarListOfFn_eq, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.prod_le_prod₀ (fun _ _ ↦ Endpoint.factor_nonneg _)
  intro i _
  exact (P (c.selectedSiteOrder i)).six_prices.1.trans_eq
    ((Q (c.selectedSiteOrder i)).six_prices.2.2 rfl).1.symm

local notation "Sites" => c.AugmentedSite c.selectedEndpoints
local notation "Rows" => c.FamilyRows c.selectedEndpoints D p

abbrev cbStartList (P : CBStartRowsAt hD c black hp) := haarListOfFn (cbStartFamily P)
abbrev cbStartDiscard (P : CBStartRowsAt hD c black hp) := (v : Sites) → Fin (P v).n
abbrev cbStartSample (P : CBStartRowsAt hD c black hp) :=
  (v : Sites) → unitaryGroup (Fin (P v).E.Dim) ℂ

def cbStartIndex (P : CBStartRowsAt hD c black hp) : Rows ≃ BoundaryIndex (cbStartList P) × cbStartDiscard P :=
  let e := (Equiv.piCongrLeft' (fun v : Sites ↦ Fin (P v).E.Dim) c.selectedSiteOrder.symm).trans
    (numberedRowTuple (cbStartFamily P))
  (Equiv.piCongrRight (fun v ↦ (P v).pack)).trans <|
    (show ((v : Sites) → Fin (P v).n × Fin (P v).E.Dim) ≃
      ((v : Sites) → Fin (P v).E.Dim) × cbStartDiscard P from
      ⟨fun a ↦ (fun v ↦ (a v).2, fun v ↦ (a v).1),
       fun a v ↦ (a.2 v, a.1 v), fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
      (e.prodCongr (Equiv.refl _))

def cbStartDirection (P : CBStartRowsAt hD c black hp) :
    (c.SelectedEdge → Direction D) ≃ BoundaryDirection (cbStartList P) :=
  c.selectedCoordinateNumberingAt.trans <| (Equiv.piCongrRight fun v ↦ (P v).dir).trans <|
    (Equiv.piCongrLeft' (fun v : Sites ↦ Fin ((D ^ 2 - 1) ^ (P v).E.selected))
      c.selectedSiteOrder.symm).trans (numberedDirectionTuple (cbStartFamily P))

def cbStartQ (P : CBStartRowsAt hD c black hp) (W : cbStartSample P) : BoundarySample (cbStartList P) :=
  checkerboardBoundarySampleInv _ (checkerboardBoundarySampleOfFn (cbStartFamily P)
    (fun i ↦ W (c.selectedSiteOrder i)))

theorem cbStartQ_surjective_aux {D n : ℕ} (es : Fin n → Endpoint D) :
    Function.Surjective (fun W ↦ checkerboardBoundarySampleInv _
      (checkerboardBoundarySampleOfFn es W)) := by
  induction n with
  | zero =>
    intro Q
    exact ⟨fun i ↦ i.elim0, @Subsingleton.elim Unit _ _ Q⟩
  | succ n ih =>
    intro Q
    obtain ⟨W, hW⟩ := ih (fun i : Fin n ↦ es i.succ) Q.2
    refine ⟨Fin.cons (α := fun i ↦ unitaryGroup (Fin (es i).Dim) ℂ) Q.1⁻¹ W, ?_⟩
    apply Prod.ext
    · exact inv_inv Q.1
    · exact hW

theorem cbStartQ_surjective (P : CBStartRowsAt hD c black hp) : Function.Surjective (cbStartQ P) := by
  intro Q
  obtain ⟨W, rfl⟩ := cbStartQ_surjective_aux (cbStartFamily P) Q
  let e := Equiv.piCongrLeft' (fun v : Sites ↦ unitaryGroup (Fin (P v).E.Dim) ℂ)
    c.selectedSiteOrder.symm
  refine ⟨e.symm W, ?_⟩
  exact congrArg (fun Y ↦ checkerboardBoundarySampleInv _
    (checkerboardBoundarySampleOfFn (cbStartFamily P) Y)) (e.apply_symm_apply W)

/-- Bound the trace-corrected price of a singleton list for every physical dimension. -/
theorem cbStart_single_price (P : CBStartRows c black hp) (x : V) (hx : c.selectedEndpoints = {x}) :
    ∃ e : Endpoint 6, cbStartList P = [e] ∧
      e.factor * (1 - 1 / (e.Dim : ℝ)) ≤
        (CheckerboardStar.detached (black x) (c.profile x).1 (c.profile x).2 : ℝ) := by
  have hm : x ∈ c.selectedEndpoints := hx.symm ▸ Finset.mem_singleton_self x
  let v : Sites := ⟨⟨x, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hm)⟩, hm⟩
  have hc : Fintype.card (Sites) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨v, fun w ↦ ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.mem_singleton.mp (hx ▸ w.property : w.val.val ∈ ({x} : Finset V))
  refine ⟨(P v).E, ?_, ?_⟩
  · have hl : (cbStartList P).length = 1 := by
      rw [cbStartList, FrontierFive.Cut.haarListOfFn_eq, List.length_ofFn, hc]
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hl
    have hv : (P v).E ∈ cbStartList P := by
      rw [cbStartList, FrontierFive.Cut.haarListOfFn_eq, List.mem_ofFn]
      exact ⟨c.selectedSiteOrder.symm v, by unfold cbStartFamily; rw [Equiv.apply_symm_apply]⟩
    rw [he, List.mem_singleton] at hv
    rw [hv, he]
  · exact (P v).six_prices.2.1

end PEPSProofs.ReadoutBorn
