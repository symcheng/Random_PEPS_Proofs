import PEPSProofs.ReadoutWickEightGauge

/-! Assign each endpoint its gauge factor before dropping torus seam bonds. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Internal ambient bonds deleted by the chosen peeling graph. -/
def wickLostInteriorEdges (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S : Finset V) : Finset (Edge G) :=
  wickInteriorEdges G G S \ wickInteriorEdges G H S

theorem prod_edge_sites_of_degree_four (hdegree : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S : Finset V) (f : V → ℝ) :
    (∏ e : Edge G, (if e.val.1 ∈ S then f e.val.1 else 1) * (if e.val.2 ∈ S then f e.val.2 else 1)) =
      ∏ x ∈ S, f x ^ 4 := by
  calc
    _ = ∏ x : V, ∏ _ : IncidentEdge G x, if x ∈ S then f x else 1 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_one, apply_ite] using
        (TNLean.PEPS.prod_incident_eq_prod_edge (G := G)
          (fun v _ ↦ if v ∈ S then (f v : ℂ) else 1)).symm
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, hdegree, ite_pow, one_pow]
      rw [← Finset.prod_filter, Finset.filter_univ_mem]

/-- A degree-four graph supplies the four gauge factors at each site.
The crossing-edge bound depends on the number of replicas. -/
theorem wickGraphSpinWeight_le_gauged_of_boundary {J : Type*} [Fintype J] [DecidableEq J]
    (hHG : H ≤ G)
    (hdegree : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    {d M b : ℝ} (hd : 1 ≤ d) (hM : 1 ≤ M) (S : Finset V) (f : Equiv.Perm J → ℝ)
    (hf : ∀ σ, 0 < f σ)
    (σ : V → Equiv.Perm J)
    (hboundary : ∀ x ∈ S, wickSpinEdgeWeight d (σ x) 1 ≤ b * f (σ x))
    (hlower : ∀ x ∈ S, M⁻¹ ≤ f (σ x))
    (hout : ∀ x ∉ S, σ x = 1) :
    wickGraphSpinWeight G d σ ≤ (∏ x ∈ S, f (σ x) ^ 4) *
      supportEdgeProduct H (fun x y ↦ wickSpinEdgeWeight d (σ x) (σ y) / (f (σ x) * f (σ y))) S *
      b ^ supportBoundaryCount G S * (M ^ 2) ^ (wickLostInteriorEdges G H S).card := by
  let endpoint (x : V) := if x ∈ S then f (σ x) else 1
  let interior (e : Edge G) := if e ∈ wickInteriorEdges G H S then
    wickSpinEdgeWeight d (σ e.val.1) (σ e.val.2) / (f (σ e.val.1) * f (σ e.val.2)) else 1
  let boundary (e : Edge G) := if e ∈ wickBoundaryEdges G S then b else 1
  let seam (e : Edge G) := if e ∈ wickLostInteriorEdges G H S then M ^ 2 else 1
  have hEndpoint : (∏ e : Edge G, endpoint e.val.1 * endpoint e.val.2) = ∏ x ∈ S, f (σ x) ^ 4 :=
    prod_edge_sites_of_degree_four hdegree S (fun x ↦ f (σ x))
  have hInterior : (∏ e : Edge G, interior e) =
      supportEdgeProduct H (fun x y ↦ wickSpinEdgeWeight d (σ x) (σ y) / (f (σ x) * f (σ y))) S := by
    unfold interior
    rw [← Finset.prod_filter, Finset.filter_univ_mem]
    exact prod_wickInteriorEdges hHG S (fun x y ↦ wickSpinEdgeWeight d (σ x) (σ y) / (f (σ x) * f (σ y)))
  have hBoundary : (∏ e : Edge G, boundary e) = b ^ supportBoundaryCount G S := by
    unfold boundary
    rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const, card_wickBoundaryEdges]
  have hSeam : (∏ e : Edge G, seam e) = (M ^ 2) ^ (wickLostInteriorEdges G H S).card := by
    unfold seam
    rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const]
  have hMin (x) (hx : x ∈ S) : 1 ≤ f (σ x) * M := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hM)).mp
    simpa only [one_div] using hlower x hx
  unfold wickGraphSpinWeight
  calc
    _ ≤ ∏ e : Edge G, ((endpoint e.val.1 * endpoint e.val.2) * interior e) * boundary e * seam e := by
      refine Finset.prod_le_prod₀ (fun e _ ↦ wickSpinEdgeWeight_nonneg (zero_le_one.trans hd) _ _)
        (fun e _ ↦ ?_)
      rcases e with ⟨⟨x, y⟩, hxy, hg⟩
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · by_cases hh : H.Adj x y
        · simp [endpoint, interior, boundary, seam, wickInteriorEdges, wickBoundaryEdges, wickLostInteriorEdges,
            hx, hy, hh, mul_div_cancel₀, (mul_pos (hf _) (hf _)).ne']
        · have hbound : 1 ≤ (f (σ x) * M) * (f (σ y) * M) := by
            simpa only [one_mul] using mul_le_mul (hMin x hx) (hMin y hy) zero_le_one
              (zero_le_one.trans (hMin x hx))
          have hbound' : 1 ≤ f (σ x) * f (σ y) * M ^ 2 := hbound.trans_eq (by ring)
          simpa [endpoint, interior, boundary, seam, wickInteriorEdges, wickBoundaryEdges,
            wickLostInteriorEdges, hx, hy, hh, hg] using
            (wickSpinEdgeWeight_le_one hd (σ x) (σ y)).trans hbound'
      · simpa [endpoint, interior, boundary, seam, wickInteriorEdges, wickBoundaryEdges,
          wickLostInteriorEdges, hx, hy, hout y hy, mul_comm] using
          hboundary x hx
      · have hcomm : wickSpinEdgeWeight d 1 (σ y) = wickSpinEdgeWeight d (σ y) 1 := by
          simp only [wickSpinEdgeWeight, wickSpinDistance_comm_of_perms (1 : Equiv.Perm J) (σ y)]
        simpa [endpoint, interior, boundary, seam, wickInteriorEdges, wickBoundaryEdges,
          wickLostInteriorEdges, hx, hy, hout x hx, hcomm, mul_comm] using
          hboundary y hy
      · simp [endpoint, interior, boundary, seam, wickInteriorEdges, wickBoundaryEdges,
          wickLostInteriorEdges, hx, hy, hout x hx, hout y hy, wickSpinEdgeWeight, wickSpinDistance, wickSpinLength]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        hEndpoint, hInterior, hBoundary, hSeam]

/-- Every crossing edge pays two inverse powers of `d`. Every dropped interior
edge pays at most `M²`, where `M⁻¹` is a lower bound on the spin gauge. -/
theorem wickGraphSpinWeight_le_gauged (hHG : H ≤ G)
    (hdegree : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    {d M : ℝ} (hd : 1 ≤ d) (hM : 1 ≤ M) (S : Finset V) (f : WickEightSpin → ℝ)
    (hf : ∀ σ, 0 < f σ)
    (hboundary : ∀ σ ∈ wickEightSpinStates, d⁻¹ ^ (wickSpinLength σ - 2) ≤ f σ)
    (hlower : ∀ σ ∈ wickEightSpinStates, M⁻¹ ≤ f σ)
    (σ : V → WickEightSpin) (hin : ∀ x ∈ S, σ x ∈ wickEightSpinStates)
    (hout : ∀ x ∉ S, σ x = 1) :
    wickGraphSpinWeight G d σ ≤ (∏ x ∈ S, f (σ x) ^ 4) *
      supportEdgeProduct H (fun x y ↦ wickEightGaugeEdge d f (σ x) (σ y)) S *
      (d⁻¹ ^ 2) ^ supportBoundaryCount G S * (M ^ 2) ^ (wickLostInteriorEdges G H S).card := by
  exact wickGraphSpinWeight_le_gauged_of_boundary hHG hdegree hd hM S f hf σ
    (fun x hx ↦ wickEightBoundaryWeight_le_gauge (hin x hx) (hboundary _ (hin x hx)))
    (fun x hx ↦ hlower _ (hin x hx)) hout

private theorem boundaryCount_add_twice_wickInteriorEdges
    (hdegree : ∀ x, Fintype.card (IncidentEdge G x) = 4) (S : Finset V) :
    2 * (wickInteriorEdges G G S).card + supportBoundaryCount G S = 4 * S.card := by
  have hp := prod_edge_sites_of_degree_four hdegree S (fun _ ↦ (2 : ℝ))
  have hterm (e : Edge G) :
      (if e.val.1 ∈ S then (2 : ℝ) else 1) * (if e.val.2 ∈ S then 2 else 1) =
        (if e ∈ wickInteriorEdges G G S then (2 : ℝ) ^ 2 else 1) *
          (if e ∈ wickBoundaryEdges G S then 2 else 1) := by
    by_cases hx : e.val.1 ∈ S <;> by_cases hy : e.val.2 ∈ S <;>
      norm_num [wickInteriorEdges, wickBoundaryEdges, hx, hy, e.property.2]
  simp_rw [hterm] at hp
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
    Finset.filter_univ_mem, Finset.filter_univ_mem, Finset.prod_const, Finset.prod_const,
    card_wickBoundaryEdges, Finset.prod_const, ← pow_mul, ← pow_add, ← pow_mul] at hp
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp

private theorem card_wickInteriorEdges_insert (hHG : H ≤ G)
    (S : Finset V) (v : V) (hv : v ∉ S) :
    (wickInteriorEdges G H (insert v S)).card = (wickInteriorEdges G H S).card + supportDegree H S v := by
  have h := supportEdgeProduct_insert H (fun _ _ ↦ (2 : ℝ)) S v hv (fun _ _ ↦ rfl)
  rw [← prod_wickInteriorEdges hHG (insert v S), ← prod_wickInteriorEdges hHG S,
    Finset.prod_const, Finset.prod_const, Finset.prod_const, ← pow_add] at h
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h

private theorem twice_wickInteriorEdges_of_rootedPeeling (hHG : H ≤ G)
    {S : Finset V} {r : V} {k : ℕ} (hp : RootedPeeling H r S k) :
    2 * (wickInteriorEdges G H S).card + 2 * k + 4 = 4 * S.card := by
  induction hp with
  | root =>
    simp [wickInteriorEdges]
    rintro x y hxy _ rfl rfl
    exact (lt_irrefl _ hxy).elim
  | @append T a v hp hv hpos hle ih =>
    rw [card_wickInteriorEdges_insert hHG T v hv, Finset.card_insert_of_notMem hv]
    split <;> omega

/-- The missing edges are exactly the excess of the two-predecessor budget
over the contribution accounted for by the ambient boundary. -/
theorem twice_wickLostInteriorEdges_add_boundary (hHG : H ≤ G)
    (hdegree : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    {S : Finset V} {r : V} {k : ℕ} (hp : RootedPeeling H r S k) :
    2 * (wickLostInteriorEdges G H S).card + supportBoundaryCount G S = 2 * k + 4 := by
  have hsub : wickInteriorEdges G H S ⊆ wickInteriorEdges G G S := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, e.property.2⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  change (wickLostInteriorEdges G H S).card + (wickInteriorEdges G H S).card =
    (wickInteriorEdges G G S).card at hcard
  have hAmbient := boundaryCount_add_twice_wickInteriorEdges hdegree S
  have hPeeled := twice_wickInteriorEdges_of_rootedPeeling hHG hp
  omega

end PEPSProofs.ReadoutBorn
