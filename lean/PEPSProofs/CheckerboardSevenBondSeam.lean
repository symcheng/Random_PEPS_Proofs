import PEPSProofs.CheckerboardSevenBondFrontier
import PEPSProofs.ReadoutWickEightGaugeBoundary
import PEPSProofs.ReadoutDeletionTorusOrder
import PEPSProofs.CheckerboardEightEndpoints

/-! Each deleted interior edge costs at most a fixed constant. The maximum
here runs over a finite set independent of the torus, support and history. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped Classical
set_option maxRecDepth 4096

def seamWeight (x y : WickEightSpin) : ℝ :=
  kernel 7 x y / (kernel 7 x 1 * kernel 7 y 1)

def seamMax : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty fun z : WickEightSpin × WickEightSpin ↦
    seamWeight z.1 z.2)

theorem seamMax_ge : 1 ≤ seamMax := by
  exact le_max_left _ _

theorem seamWeight_le (x y : WickEightSpin) : seamWeight x y ≤ seamMax := by
  exact le_trans (Finset.le_sup' (fun z : WickEightSpin × WickEightSpin ↦ seamWeight z.1 z.2)
    (Finset.mem_univ (x, y))) (le_max_right _ _)

theorem seamWeight_mul (x y : WickEightSpin) :
    kernel 7 x 1 * kernel 7 y 1 * seamWeight x y = kernel 7 x y := by
  have hpos (a : WickEightSpin) : 0 < kernel 7 a 1 := by
    rw [kernel_boundary _ _ (Or.inr rfl)]
    positivity
  rw [seamWeight, mul_div_cancel₀ _ (mul_pos (hpos x) (hpos y)).ne']

variable {V : Type*} [Fintype V] [LinearOrder V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

theorem cut_edges (hj : J ≤ G) (hd : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S : Finset V) (σ : V → WickEightSpin) (hout : ∀ x ∉ S, σ x = 1) :
    (∏ e : Edge G, kernel 7 (σ e.val.1) (σ e.val.2)) ≤
      (∏ x ∈ S, kernel 7 (σ x) 1 ^ 4) *
      supportEdgeProduct J (fun x y ↦ seamWeight (σ x) (σ y)) S *
      seamMax ^ (wickLostInteriorEdges G J S).card := by
  let p (x : V) := if x ∈ S then kernel 7 (σ x) 1 else 1
  let active (e : Edge G) := if e ∈ wickInteriorEdges G J S then
    seamWeight (σ e.val.1) (σ e.val.2) else 1
  let cut (e : Edge G) := if e ∈ wickLostInteriorEdges G J S then seamMax else 1
  have hi : (∏ e : Edge G, active e) = supportEdgeProduct J (fun x y ↦ seamWeight (σ x) (σ y)) S := by
    unfold active
    rw [← Finset.prod_filter, Finset.filter_univ_mem]
    exact prod_wickInteriorEdges hj S (fun x y ↦ seamWeight (σ x) (σ y))
  have hc : (∏ e : Edge G, cut e) = seamMax ^ (wickLostInteriorEdges G J S).card := by
    unfold cut
    rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const]
  have he : (∏ e : Edge G, p e.val.1 * p e.val.2) = ∏ x ∈ S, kernel 7 (σ x) 1 ^ 4 :=
    prod_edge_sites_of_degree_four hd S (fun x ↦ kernel 7 (σ x) 1)
  rw [← he, ← hi, ← hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ kernel_nonneg _ _) fun e _ ↦ ?_
  rcases e with ⟨⟨x, y⟩, _, hxy⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · by_cases ha : J.Adj x y
    · simp [active, cut, p, wickInteriorEdges, wickLostInteriorEdges, ha, hx, hy, seamWeight_mul]
    have hb := mul_le_mul_of_nonneg_left (seamWeight_le (σ x) (σ y))
      (mul_nonneg (kernel_nonneg (D := 7) (σ x) 1) (kernel_nonneg (D := 7) (σ y) 1))
    rw [seamWeight_mul] at hb
    simpa [active, cut, p, wickLostInteriorEdges, wickInteriorEdges, ha, hxy, hx, hy] using hb
  · simp [active, cut, p, wickLostInteriorEdges, wickInteriorEdges, hx, hy, hout y hy]
  · simp [active, cut, p, wickLostInteriorEdges, wickInteriorEdges, hx, hy, hout x hx, kernel_comm 1]
  simp [active, cut, p, wickLostInteriorEdges, wickInteriorEdges, hx, hy, hout x hx, hout y hy,
    kernel_boundary (D := 7) 1 1 (Or.inr rfl), wickSpinLength]

omit [Fintype V] in
theorem seam_cancel (S : Finset V) (hdeg : ∀ x ∈ S, supportDegree J S x ≤ 4)
    (σ : V → WickEightSpin) :
    (∏ x ∈ S, kernel 7 (σ x) 1 ^ 4) *
      supportEdgeProduct J (fun x y ↦ seamWeight (σ x) (σ y)) S =
    (∏ x ∈ S, kernel 7 (σ x) 1 ^ (4 - supportDegree J S x)) *
      supportEdgeProduct J (fun x y ↦ kernel 7 (σ x) (σ y)) S := by
  let f (x : V) := kernel 7 (σ x) 1
  have h : (∏ x ∈ S, kernel 7 (σ x) 1 ^ 4) =
      (∏ x ∈ S, f x ^ (4 - supportDegree J S x)) * ∏ x ∈ S, f x ^ supportDegree J S x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [← pow_add, Nat.sub_add_cancel (hdeg x hx)]
  rw [h, mul_assoc, ← CheckerboardEight.endpoint_product, ← CheckerboardEight.edge_mul]
  exact congrArg (_ * ·) (supportEdgeProduct_congr J S fun x _ y _ ↦ seamWeight_mul (σ x) (σ y))

theorem field_lift (hj : J ≤ G) (hd : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S : Finset V) (hdeg : ∀ x ∈ S, supportDegree J S x ≤ 4)
    (h : V → Option (Fin 2)) (r : V) (σ : V → WickEightSpin) (hσ : σ ∈ wickEightSupportFields S) :
    price h r σ * (∏ e : Edge G, kernel 7 (σ e.val.1) (σ e.val.2)) ≤
      (∏ x ∈ S, liftSite J S h r x (σ x)) *
        supportEdgeProduct J (fun x y ↦ kernel 7 (σ x) (σ y)) S *
        seamMax ^ (wickLostInteriorEdges G J S).card := by
  have ho := (Finset.mem_filter.mp hσ).2.2
  have he : price h r σ = ∏ x ∈ S, sitePrice h r x (σ x) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
    simp [sitePrice, ho x hx, wickSpinLength]
  have hb := cut_edges hj hd S σ ho
  rw [seam_cancel S hdeg σ] at hb
  refine (mul_le_mul_of_nonneg_left hb (price_nonneg h r σ)).trans_eq ?_
  simp only [he, liftSite, Finset.prod_mul_distrib, mul_assoc]

theorem field_sum_lift (S : Finset V) (h : V → Option (Fin 2)) (r : V) :
    (∑ σ ∈ wickEightSupportFields S, (∏ x ∈ S, liftSite J S h r x (σ x)) *
      supportEdgeProduct J (fun x y ↦ kernel 7 (σ x) (σ y)) S) =
      supportSpinSum J (fun _ ↦ wickEightSpinStates) (kernel 7) (liftSite J S h r) S := by
  let restrict (σ : V → WickEightSpin) : ∀ x ∈ S, WickEightSpin := fun x _ ↦ σ x
  have he (σ : V → WickEightSpin) (hσ : σ ∈ wickEightSupportFields S) :
      spinAt S (restrict σ) = σ := by
    funext x
    by_cases hx : x ∈ S
    · exact dite_eq_left hx
    exact (dite_eq_right hx).trans ((Finset.mem_filter.mp hσ).2.2 x hx).symm
  unfold supportSpinSum
  refine Finset.sum_nbij' restrict (spinAt S) ?_ ?_ he ?_ ?_
  · exact fun _ hσ ↦ Finset.mem_pi.mpr (Finset.mem_filter.mp hσ).2.1
  · intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun x hx ↦ dite_eq_right hx⟩
    intro x hx
    rw [spinAt, dite_eq_left hx]
    exact Finset.mem_pi.mp hσ x hx
  · intro σ _
    funext x hx
    exact dite_eq_left hx
  intro σ hσ
  rw [he σ hσ]

theorem lifted_field_sum_le (H : SpinChecks) (hj : J ≤ G) (hd : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S : Finset V) (hdeg : ∀ x ∈ S, supportDegree J S x ≤ 4)
    (h : V → Option (Fin 2)) (r : V) (c : V → Bool) (hw : ∀ x, c x = true → h x = none)
    (hc : ∀ a b, G.Adj a b → c b = !(c a)) {k : ℕ} (hp : RootedPeeling J r S k) :
    (∑ σ ∈ wickEightSupportFields S,
      price h r σ * ∏ e : Edge G, kernel 7 (σ e.val.1) (σ e.val.2)) ≤
      37577 * (∏ x ∈ S.erase r, liftRate (c x) (supportDegree J S x)) * oneRate ^ k *
        seamMax ^ (wickLostInteriorEdges G J S).card := by
  refine (Finset.sum_le_sum (field_lift hj hd S hdeg h r)).trans ?_
  rw [← Finset.sum_mul, field_sum_lift]
  exact mul_le_mul_of_nonneg_right
    (lift_spin_bound J S h r c H hw (fun x y he ↦ hc x y (hj he)) hdeg hp)
    (pow_nonneg (zero_le_one.trans seamMax_ge) _)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
