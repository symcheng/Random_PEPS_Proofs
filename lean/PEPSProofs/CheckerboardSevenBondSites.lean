import PEPSProofs.CheckerboardSevenBondBasis
import PEPSProofs.CheckerboardSevenMarkedExpansion
import TNLean.PEPS.GraphInsertedBondState
import TNLean.PEPS.FundamentalTheorem.GaugeAction

/-! Resolve an arbitrary site operator in the normalized bond basis.
The right endpoint of each oriented edge uses the transpose. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge edgeLeftIncident edgeRightIncident)
open scoped Classical

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : ℕ} [NeZero D]

abbrev LocalPair (G : SimpleGraph V) (D : ℕ) (v : V) := IncidentEdge G v → Pair D

def leg (v : V) (e : IncidentEdge G v) (j : Fin (D ^ 2)) (x : Pair D) : ℂ :=
  if e.val.val.1 = v then bondKernel j x else bondKernel j x.swap

theorem leg_pair (e : Edge G) (x y : Pair D) :
    ∑ j, leg e.val.1 (edgeLeftIncident e) j x * leg e.val.2 (edgeRightIncident e) j y =
      (D : ℂ)⁻¹ * (1 : Matrix (Pair D) (Pair D) ℂ) y x := by
  simpa only [leg, edgeLeftIncident, edgeRightIncident, ite_true, ne_of_lt e.2.1, ite_false]
    using kernel_pair x y

theorem leg_trace (v : V) (e : IncidentEdge G v) (j : Fin (D ^ 2)) :
    ∑ x : Pair D, leg v e j x * (if x.1 = x.2 then (1 : ℂ) else 0) =
      if j = 0 then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa only [leg, Prod.swap, ite_self] using kernel_trace j

variable [Fintype V] [DecidableRel G.Adj]

def siteEntry (M : SiteOperators G D) (v : V) (q : LocalPair G D v) : ℂ :=
  M v (fun e ↦ (q e).1) (fun e ↦ (q e).2)

def localChange (v : V) (i : SiteIndex G (D ^ 2) v) (q : LocalPair G D v) : ℂ :=
  ∏ e, leg v e (i e) (q e)

def coefficients (M : SiteOperators G D) : Coefficients G (D ^ 2) :=
  fun v i ↦ ∑ q, localChange v i q * siteEntry M v q

omit [NeZero D] in
theorem entry_one (M : SiteOperators G D) (v : V) (hv : M v = 1) (q : LocalPair G D v) :
    siteEntry M v q = ∏ e, if (q e).1 = (q e).2 then (1 : ℂ) else 0 := by
  simp only [siteEntry, hv, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- The identity background is supported only at the all-zero label. -/
theorem coefficients_one (M : SiteOperators G D) (v : V) (hv : M v = 1) :
    coefficients M v = unitCoeff v := by
  funext i
  let t (e : IncidentEdge G v) (x : Pair D) :=
    leg v e (i e) x * (if x.1 = x.2 then (1 : ℂ) else 0)
  simp only [coefficients, localChange, entry_one M v hv, ← Finset.prod_mul_distrib]
  change (∑ q : LocalPair G D v, ∏ e, t e (q e)) = _
  rw [← Fintype.prod_sum t]
  have h (e : IncidentEdge G v) : ∑ x, t e x = if i e = 0 then 1 else 0 := leg_trace v e (i e)
  simp only [h, Fintype.prod_boole, unitCoeff, funext_iff, Pi.zero_apply]

theorem coefficients_congr {M N : SiteOperators G D} {v : V} (h : M v = N v) :
    coefficients M v = coefficients N v := by
  funext i
  simp only [coefficients, siteEntry, h]

theorem coefficients_update (M N : SiteOperators G D) (r : V) :
    coefficients (Function.update M r (N r)) =
      Function.update (coefficients M) r (coefficients N r) := by
  funext v
  by_cases h : v = r
  · subst v
    rw [Function.update_self]
    exact coefficients_congr (Function.update_self _ _ _)
  · rw [Function.update_of_ne h]
    exact coefficients_congr (Function.update_of_ne h _ _)

theorem coefficients_restrict (M : SiteOperators G D) (B : Finset V) :
    coefficients (fun v ↦ if v ∈ B then M v else 1) = restrictTo (coefficients M) B := by
  funext v
  by_cases h : v ∈ B
  · have he := coefficients_congr (G := G) (M := fun w ↦ if w ∈ B then M w else 1)
      (N := M) (v := v) (ite_eq_left h)
    exact he.trans (funext fun i ↦ (ite_eq_left h).symm)
  · have he := coefficients_one (G := G) (D := D) (fun w ↦ if w ∈ B then M w else 1) v (ite_eq_right h)
    exact he.trans (funext fun i ↦ (ite_eq_right h).symm)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
