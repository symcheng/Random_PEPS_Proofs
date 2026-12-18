import PEPSProofs.CheckerboardGaugeRows
import PEPSProofs.ReadoutWickEightGaugeBoundary
import PEPSProofs.ReadoutWickFieldPeeling
import PEPSProofs.ReadoutDeletionTorusOrder
import TNLean.PEPS.TorusNativeOrientation

/-! Transfer the four-copy row estimate to the original torus.
Keep the support boundary distinct from the internal bonds lost at the seam. -/

open TNLean.PEPS (IncidentEdge TorusVertex torusGraph card_torusIncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardGauge

theorem crossing {d : ℝ} (hd : 6 ≤ d) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    wickSpinEdgeWeight d σ 1 ≤ d⁻¹ * gauge σ := by
  have hlen := wickSpinLength_pos_of_mem σ hσ
  rw [wickSpinEdgeWeight, wickSpinDistance_comm σ 1, wickSpinDistance, inv_one, one_mul,
    show wickSpinLength σ = 1 + (wickSpinLength σ - 1) by omega, pow_add, pow_one]
  exact mul_le_mul_of_nonneg_left (boundary (by linarith) hσ) (by positivity)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A lost internal bond costs at most four. A true crossing contributes
the inverse bond dimension and the gauge at its occupied endpoint. -/
theorem fields_le (hHG : H ≤ G) (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    {d : ℝ} (hd : 6 ≤ d) {R : ℝ} (hR : Discount d R)
    {r : V} {S : Finset V} {k : ℕ} (hp : RootedPeeling H r S k)
    {t : WickSpin} (ht : t ∈ wickSpinStates) :
    (∑ σ ∈ (wickSupportFields S).filter (fun σ ↦ σ r = t), wickGraphSpinWeight G d σ) ≤
      d⁻¹ ^ supportBoundaryCount G S *
        (4 ^ (wickLostInteriorEdges G H S).card * (charge d ^ S.card * R ^ (k + 2))) := by
  let F := (wickSupportFields S).filter (fun σ ↦ σ r = t)
  let w (σ : V → WickSpin) := (∏ x ∈ S, gauge (σ x) ^ 4) *
    supportEdgeProduct H (fun x y ↦ edge d (σ x) (σ y)) S
  have hs : (∑ σ ∈ F, w σ) ≤ charge d ^ S.card * R ^ (k + 2) := by
    unfold F
    rw [sum_wickSupportFields_fixed_root w S (rootedPeeling_root_card H hp).1 ht]
    exact total_le H hp hd hR ht
  let b := d⁻¹ ^ supportBoundaryCount G S
  let a := (4 : ℝ) ^ (wickLostInteriorEdges G H S).card
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ a)) (by positivity : 0 ≤ b))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  obtain ⟨_, hin, hout⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
  have he := wickGraphSpinWeight_le_gauged_of_boundary hHG hdeg (by linarith : 1 ≤ d)
    (by norm_num : (1 : ℝ) ≤ 2) S gauge gauge_pos σ
    (fun x hx ↦ crossing hd (hin x hx))
    (fun x _ ↦ by simpa only [one_div] using (gauge_bounds (σ x)).1) hout
  change wickGraphSpinWeight G d σ ≤ w σ * b * ((2 : ℝ) ^ 2) ^ _ at he
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at he
  exact he.trans_eq (show w σ * b * a = b * (a * w σ) by ring)

/-- Uniform in the side length. Only the missing interior edges carry
the factor four, so it appears to the power 2 |S| / L. -/
theorem torus_fields {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    [LinearOrder (TorusVertex L L)] {d : ℝ} (hd : 6 ≤ d) {R : ℝ} (hR : Discount d R)
    (S : Finset (TorusVertex L L)) {r : TorusVertex L L} (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    {t : WickSpin} (ht : t ∈ wickSpinStates) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    (∑ σ ∈ (wickSupportFields S).filter (fun σ ↦ σ r = t), wickGraphSpinWeight Q d σ) ≤
      d⁻¹ ^ supportBoundaryCount Q S * (R ^ ((supportBoundaryCount Q S : ℝ) / 2) *
        4 ^ (2 * (S.card : ℝ) / L) * charge d ^ S.card) := by
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let Q := torusGraph L L
  obtain ⟨J, dec, k, hJ, hp₀, hk⟩ := torus_rootedDeletionPeeling S ⟨r, hr⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hdeg (x : TorusVertex L L) : Fintype.card (IncidentEdge Q x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hp : @RootedPeeling (TorusVertex L L) LinearOrder.toDecidableEq J dec r S k :=
    (congrArg (fun f ↦ @RootedPeeling (TorusVertex L L) f J dec r S k) hDec) ▸ hp₀
  have hBoundary := congrArg (fun f : DecidableEq (TorusVertex L L) ↦
    @supportBoundaryCount (TorusVertex L L) _ f Q _ S) hDec
  rw [hBoundary] at hk
  let lost := (wickLostInteriorEdges Q J S).card
  have hLost : 2 * lost + supportBoundaryCount Q S = 2 * k + 4 :=
    twice_wickLostInteriorEdges_add_boundary hJ hdeg hp
  have hLost' : (2 * lost) * L + supportBoundaryCount Q S * L = (2 * k + 4) * L := by
    rw [← Nat.add_mul, hLost]
  have hkQ : (2 * k + 4) * L ≤ supportBoundaryCount Q S * L + 4 * S.card := hk
  have hseam : lost * L ≤ 2 * S.card := by
    rw [Nat.mul_assoc] at hLost'
    omega
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hx : (lost : ℝ) ≤ 2 * (S.card : ℝ) / L :=
    (le_div_iff₀ hL).mpr (by exact_mod_cast hseam)
  have hc := zero_le_one.trans (charge_ge_one (by linarith : 0 < d))
  have hprice : R ^ (k + 2) ≤ R ^ ((supportBoundaryCount Q S : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hR.pos hR.le_one
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : supportBoundaryCount Q S ≤ (k + 2) * 2)
  have hfour : (4 : ℝ) ^ lost ≤ 4 ^ (2 * (S.card : ℝ) / L) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  refine (fields_le hJ hdeg hd hR hp ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_assoc, mul_comm _ (R ^ (k + 2))]
  have hpos := hR.pos
  rw [mul_assoc _ (4 ^ (2 * (S.card : ℝ) / L))]
  exact mul_le_mul hprice (mul_le_mul_of_nonneg_right hfour (pow_nonneg hc _))
    (by positivity) (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardGauge
