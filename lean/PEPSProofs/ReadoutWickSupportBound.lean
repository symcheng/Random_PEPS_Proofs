import PEPSProofs.ReadoutWickRootSpins
import PEPSProofs.ReadoutWickPeeling
import PEPSProofs.ReadoutDeletionTorusOrder

/-! Compare the native spin product with its boundary charge and a peeled support. -/

open ManyBody (Edge)
open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Ambient edges crossing between the support and its complement. -/
def wickBoundaryEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Edge G) :=
  Finset.univ.filter fun e ↦ (e.val.1 ∈ S ∧ e.val.2 ∉ S) ∨ (e.val.2 ∈ S ∧ e.val.1 ∉ S)

theorem card_wickBoundaryEdges (S : Finset V) :
    (wickBoundaryEdges G S).card = supportBoundaryCount G S := by
  classical
  let T := S.sigma fun x ↦ G.neighborFinset x \ S
  let f (e : Edge G) : Σ _ : V, V := if e.val.1 ∈ S then ⟨e.val.1, e.val.2⟩ else ⟨e.val.2, e.val.1⟩
  let A (p : Σ _ : V, V) (hp : p ∈ T) : G.Adj p.1 p.2 :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).1
  let g (p : Σ _ : V, V) (hp : p ∈ T) := Edge.ofAdj (A p hp)
  change (wickBoundaryEdges G S).card = ∑ v ∈ S, (G.neighborFinset v \ S).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun e _ ↦ f e) g ?_ ?_ ?_ ?_
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · simp [f, hx, hy, e.property.2]
    · simp [f, hx, hy, e.property.2.symm]
  · intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_sigma.mp hp
    have hyn := (Finset.mem_sdiff.mp hy).2
    rcases Edge.ofAdj_endpoints (A p hp) with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · simp [g, wickBoundaryEdges, e₀, e₁, hx, hyn]
    · simp [g, wickBoundaryEdges, e₀, e₁, hx, hyn]
  · intro e he
    unfold g
    apply Edge.ofAdj_eq_of_endpoints
    by_cases hx : e.val.1 ∈ S <;> simp [f, hx]
  · intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_sigma.mp hp
    have hyn := (Finset.mem_sdiff.mp hy).2
    rcases Edge.ofAdj_endpoints (A p hp) with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · cases p
      simp [f, g, e₀, e₁, hx]
    · cases p
      simp [f, g, e₀, e₁, hyn]

/-- Ambient edges retained by `H` with both endpoints in `S`. -/
def wickInteriorEdges (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S : Finset V) : Finset (Edge G) :=
  Finset.univ.filter fun e ↦ e.val.1 ∈ S ∧ e.val.2 ∈ S ∧ H.Adj e.val.1 e.val.2

theorem prod_wickInteriorEdges (hHG : H ≤ G) (S : Finset V) (weight : V → V → ℝ) :
    (∏ e ∈ wickInteriorEdges G H S, weight e.val.1 e.val.2) = supportEdgeProduct H weight S := by
  classical
  unfold supportEdgeProduct
  rw [← Finset.prod_product S S (fun p : V × V ↦
    if H.Adj p.1 p.2 ∧ p.1 < p.2 then weight p.1 p.2 else 1),
    ← Finset.prod_filter]
  refine Finset.prod_bij (fun e _ ↦ e.val) ?_ (fun _ _ _ _ he ↦ Subtype.ext he) ?_ (fun _ _ ↦ rfl)
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he'.1, he'.2.1⟩, he'.2.2, e.property.1⟩
  · intro p hp
    obtain ⟨hS, hA, hl⟩ := Finset.mem_filter.mp hp
    refine ⟨⟨p, hl, hHG hA⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hS).1,
      (Finset.mem_product.mp hS).2, hA⟩

private theorem wickSpinEdgeWeight_one {J : Type*} [Fintype J] [DecidableEq J] (d : ℝ) :
    wickSpinEdgeWeight d (1 : Equiv.Perm J) 1 = 1 := by
  simp [wickSpinEdgeWeight, wickSpinDistance, wickSpinLength]

private theorem wickSpinEdgeWeight_comm {J : Type*} [Fintype J] [DecidableEq J] (d : ℝ)
    (s t : Equiv.Perm J) :
    wickSpinEdgeWeight d s t = wickSpinEdgeWeight d t s := by
  rw [wickSpinEdgeWeight, wickSpinEdgeWeight, wickSpinDistance_comm_of_perms]

/-- Each crossing bond pays the minimum required transposition length. -/
theorem wickGraphSpinWeight_le_peeled_of_length {J : Type*} [Fintype J] [DecidableEq J]
    (hHG : H ≤ G) {d : ℝ} (hd : 1 ≤ d) (S : Finset V) (k : ℕ) {σ : V → Equiv.Perm J}
    (hin : ∀ x ∈ S, k ≤ wickSpinLength (σ x)) (hout : ∀ x ∉ S, σ x = 1) :
    wickGraphSpinWeight G d σ ≤ wickInteriorWeight H d S σ * (d⁻¹ ^ k) ^ supportBoundaryCount G S := by
  classical
  let wi (e : Edge G) := if e ∈ wickInteriorEdges G H S then wickSpinEdgeWeight d (σ e.val.1) (σ e.val.2) else 1
  let wb (e : Edge G) := if e ∈ wickBoundaryEdges G S then d⁻¹ ^ k else 1
  have hwi : (∏ e, wi e) = wickInteriorWeight H d S σ := by
    unfold wi
    rw [← Finset.prod_filter]
    have he : (Finset.univ : Finset (Edge G)).filter (fun e ↦ e ∈ wickInteriorEdges G H S) =
        wickInteriorEdges G H S := by ext; simp
    rw [he]
    exact prod_wickInteriorEdges hHG S (fun x y ↦ wickSpinEdgeWeight d (σ x) (σ y))
  have hwb : (∏ e, wb e) = (d⁻¹ ^ k) ^ supportBoundaryCount G S := by
    unfold wb
    rw [← Finset.prod_filter]
    have he : (Finset.univ : Finset (Edge G)).filter (fun e ↦ e ∈ wickBoundaryEdges G S) =
        wickBoundaryEdges G S := by ext; simp
    rw [he, Finset.prod_const, card_wickBoundaryEdges]
  calc
    _ ≤ ∏ e : Edge G, wi e * wb e := by
      unfold wickGraphSpinWeight
      refine Finset.prod_le_prod₀ (fun e _ ↦ wickSpinEdgeWeight_nonneg (zero_le_one.trans hd) _ _) fun e _ ↦ ?_
      by_cases hx : e.val.1 ∈ S <;> by_cases hy : e.val.2 ∈ S
      · by_cases hH : H.Adj e.val.1 e.val.2
        · simp [wi, wb, wickInteriorEdges, wickBoundaryEdges, hx, hy, hH]
        · simpa [wi, wb, wickInteriorEdges, wickBoundaryEdges, hx, hy, hH] using
            wickSpinEdgeWeight_le_one hd (σ e.val.1) (σ e.val.2)
      · simpa [wi, wb, wickInteriorEdges, wickBoundaryEdges, hx, hy, hout _ hy] using
          wickSpinBoundaryWeight_le_of_length hd (hin _ hx)
      · rw [wickSpinEdgeWeight_comm]
        simpa [wi, wb, wickInteriorEdges, wickBoundaryEdges, hx, hy, hout _ hx] using
          wickSpinBoundaryWeight_le_of_length hd (hin _ hy)
      · simp [wi, wb, wickInteriorEdges, wickBoundaryEdges, hx, hy, hout _ hx, hout _ hy, wickSpinEdgeWeight_one]
    _ = _ := by rw [Finset.prod_mul_distrib, hwi, hwb]

/-- A crossing edge in the four-copy expansion contributes at most `d⁻¹`. -/
theorem wickGraphSpinWeight_le_peeled (hHG : H ≤ G) {d : ℝ} (hd : 1 ≤ d) (S : Finset V)
    {σ : V → WickSpin} (hσ : σ ∈ wickSupportFields S) :
    wickGraphSpinWeight G d σ ≤ wickInteriorWeight H d S σ * d⁻¹ ^ supportBoundaryCount G S := by
  obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hσ).2
  simpa only [pow_one] using wickGraphSpinWeight_le_peeled_of_length hHG hd S 1
    (fun x hx ↦ wickSpinLength_pos_of_mem _ (hin x hx)) hout

/-- The sharp moment pays the boundary penalty and the internal spin sum of
the adjacency subgraph selected for the support. -/
theorem lintegral_deletionSharpActivity_sq_le_peeled {D : ℕ} (hD : 0 < D)
    (hHG : H ≤ G) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (hr : r ∈ S) (a : Fin 2) :
    (∫⁻ x, deletionSharpActivity q h B S r a x ^ (2 : ℕ) ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal (2 * purity q ^ (S.card - 1) *
        ((∑ σ ∈ wickSupportFields S, wickInteriorWeight H D S σ) * (D : ℝ)⁻¹ ^ supportBoundaryCount G S)) := by
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hp : 0 ≤ purity q := by unfold purity; positivity
  refine (lintegral_deletionSharpActivity_sq_le_fieldSum hD hq hq₁ h B S r hr a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (pow_nonneg hp _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun σ hσ ↦ wickGraphSpinWeight_le_peeled hHG hd S hσ

end PEPSProofs.ReadoutBorn
