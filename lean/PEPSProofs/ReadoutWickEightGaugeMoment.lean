import PEPSProofs.ReadoutWickEightGaugeBoundary
import TNLean.PEPS.TorusNativeOrientation

/-! The eight-copy row bounds control the native truncated-readout moment. -/

open MeasureTheory ManyBody
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph card_torusIncidentEdge)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem wickEightGaugeSum_eq_fields (d : ℝ) (f : WickEightSpin → ℝ) (S : Finset V) :
    wickEightGaugeSum H d f S = ∑ σ ∈ wickEightSupportFields S,
      (∏ x ∈ S, wickEightGaugeSite f (σ x)) *
        supportEdgeProduct H (fun x y ↦ wickEightGaugeEdge d f (σ x) (σ y)) S := by
  classical
  let restrict (σ : V → WickEightSpin) : ∀ x ∈ S, WickEightSpin := fun x _ ↦ σ x
  have extend (σ : V → WickEightSpin) (hσ : σ ∈ wickEightSupportFields S) :
      spinAt S (restrict σ) = σ := by
    funext x
    by_cases hx : x ∈ S
    · exact dite_eq_left hx
    · exact (dite_eq_right hx).trans ((Finset.mem_filter.mp hσ).2.2 x hx).symm
  symm
  unfold wickEightGaugeSum supportSpinSum
  refine Finset.sum_nbij' restrict (spinAt S) ?_ ?_ extend ?_ ?_
  · intro σ hσ
    exact Finset.mem_pi.mpr ((Finset.mem_filter.mp hσ).2.1)
  · intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx
      simpa only [spinAt, dite_eq_left hx] using (Finset.mem_pi.mp hσ) x hx
    · exact fun x hx ↦ dite_eq_right hx
  · intro σ _
    funext x hx
    exact dite_eq_left hx
  · intro σ hσ
    rw [extend σ hσ]

private theorem wickEightTracedWeight_le_sites (S : Finset V) {r : V} (hr : r ∈ S)
    {σ : V → WickEightSpin} (hσ : σ ∈ wickEightSupportFields S) :
    wickEightTracedWeight S r σ ≤ (64 * (1 / 4 : ℝ) ^ (S.card - 1)) *
      ∏ x ∈ S, wickEightExtractedWeight (σ x) := by
  have hlen : wickSpinLength (σ r) ≤ 8 := by
    unfold wickSpinLength
    exact (Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ (σ r).support)
  have hroot : 1 ≤ 64 * wickEightExtractedWeight (σ r) := by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
      (show wickSpinLength (σ r) - 2 ≤ 6 by omega)
    dsimp [wickEightExtractedWeight]
    norm_num at h
    linarith
  rw [wickEightTracedWeight_eq_extracted S r hr hσ, ← Finset.mul_prod_erase S _ hr]
  calc
    _ = (1 * (1 / 4 : ℝ) ^ (S.card - 1)) * ∏ x ∈ S.erase r, wickEightExtractedWeight (σ x) := by ring
    _ ≤ ((64 * wickEightExtractedWeight (σ r)) * (1 / 4 : ℝ) ^ (S.card - 1)) *
          ∏ x ∈ S.erase r, wickEightExtractedWeight (σ x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (by positivity))
        (Finset.prod_nonneg fun x _ ↦ by unfold wickEightExtractedWeight; positivity)
    _ = _ := by ring

/-- Transfer the weighted graph sum to the traced-root Wick expansion.
The unweighted root costs only the absolute prefactor `64`. -/
theorem wickEightTracedFieldSum_le_gaugeSum (hHG : H ≤ G)
    (hdegree : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    {d M : ℝ} (hd : 1 ≤ d) (hM : 1 ≤ M) (S : Finset V) {r : V} (hr : r ∈ S)
    (f : WickEightSpin → ℝ) (hf : ∀ σ, 0 < f σ)
    (hboundary : ∀ σ ∈ wickEightSpinStates, d⁻¹ ^ (wickSpinLength σ - 2) ≤ f σ)
    (hlower : ∀ σ ∈ wickEightSpinStates, M⁻¹ ≤ f σ) :
    wickEightTracedFieldSum G d S r ≤ (64 * (1 / 4 : ℝ) ^ (S.card - 1)) * wickEightGaugeSum H d f S *
      (d⁻¹ ^ 2) ^ supportBoundaryCount G S * (M ^ 2) ^ (wickLostInteriorEdges G H S).card := by
  unfold wickEightTracedFieldSum
  rw [wickEightGaugeSum_eq_fields, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hσ).2
  let edgeWeight := supportEdgeProduct H (fun x y ↦ wickEightGaugeEdge d f (σ x) (σ y)) S
  let common := edgeWeight * (d⁻¹ ^ 2) ^ supportBoundaryCount G S * (M ^ 2) ^ (wickLostInteriorEdges G H S).card
  have hcommon : 0 ≤ common := by
    have he : 0 ≤ edgeWeight := supportEdgeProduct_nonneg H _ S fun x _ y _ ↦
      wickEightGaugeEdge_nonneg (zero_le_one.trans hd) f hf (σ x) (σ y)
    unfold common
    positivity
  have htr : 0 ≤ wickEightTracedWeight S r σ := by
    unfold wickEightTracedWeight
    exact Finset.prod_nonneg fun x _ ↦ by positivity
  have ht := wickEightTracedWeight_le_sites S hr hσ
  have he := wickGraphSpinWeight_le_gauged hHG hdegree hd hM S f hf hboundary hlower σ hin hout
  calc
    _ ≤ wickEightTracedWeight S r σ * (∏ x ∈ S, f (σ x) ^ 4) * common := by
      have h := mul_le_mul_of_nonneg_left he htr
      unfold common edgeWeight
      convert h using 1
      ring
    _ ≤ ((64 * (1 / 4 : ℝ) ^ (S.card - 1)) * (∏ x ∈ S, wickEightExtractedWeight (σ x)) *
        (∏ x ∈ S, f (σ x) ^ 4)) * common :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hcommon
    _ = _ := by
      unfold common edgeWeight wickEightGaugeSite
      rw [Finset.prod_mul_distrib]
      ring

/-- Given the two certificate rows, the actual noisy Gaussian fourth moment
on the square torus has the required perimeter, seam and size factors. -/
theorem torus_lintegral_deletionSharpActivity_fourth_le_gaugeRows {L D : ℕ}
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hD : 0 < D)
    {M c₁ c₂ : ℝ} (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (f : WickEightSpin → ℝ) (hf : ∀ σ, 0 < f σ)
    (hboundary : ∀ σ ∈ wickEightSpinStates, (D : ℝ)⁻¹ ^ (wickSpinLength σ - 2) ≤ f σ)
    (hlower : ∀ σ ∈ wickEightSpinStates, M⁻¹ ≤ f σ)
    (h₁ : ∀ s ∈ wickEightSpinStates, wickEightGaugeRow D f 1 s ≤ c₁ * f s)
    (h₂ : ∀ s ∈ wickEightSpinStates, wickEightGaugeRow D f 2 s ≤ c₂ * f s ^ 2)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : TorusVertex L L → Option (Fin 2))
    (B S : Finset (TorusVertex L L)) (r : TorusVertex L L) (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (a : Fin 2) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    ∃ (k lost : ℕ), k ≤ S.card - 1 ∧
      (2 * k + 4) * L ≤ supportBoundaryCount Q S * L + 4 * S.card ∧
      (2 * lost) * L ≤ 4 * S.card ∧
      (∫⁻ x, deletionSharpActivity q h B S r a x ^ (4 : ℕ) ∂gaussianGraphLaw Q D 2) ≤
        ENNReal.ofReal (1024 * (((1 + (1 - 2 * q)) ^ (8 : ℕ)) / 4) ^ (S.card - 1) *
          (∑ τ ∈ wickEightSpinStates, wickEightGaugeSite f τ) * c₁ ^ k * c₂ ^ (S.card - 1 - k) *
          (D : ℝ)⁻¹ ^ (2 * supportBoundaryCount Q S) * M ^ (2 * lost)) := by
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let Q := torusGraph L L
  obtain ⟨J, dec, k, hJ, hp, hk⟩ := torus_rootedDeletionPeeling S ⟨r, hr⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hdeg (x : TorusVertex L L) : Fintype.card (IncidentEdge Q x) = 4 := card_torusIncidentEdge x
  let lost := (wickLostInteriorEdges Q J S).card
  have hLost : 2 * lost + supportBoundaryCount Q S = 2 * k + 4 :=
    twice_wickLostInteriorEdges_add_boundary hJ hdeg hp
  have hLost' : (2 * lost) * L + supportBoundaryCount Q S * L = (2 * k + 4) * L := by
    rw [← Nat.add_mul, hLost]
  have hkQ : (2 * k + 4) * L ≤ supportBoundaryCount Q S * L + 4 * S.card := hk
  have hseam : (2 * lost) * L ≤ 4 * S.card := by
    have h := hLost'.le.trans hkQ
    omega
  refine ⟨k, lost, (rootedPeeling_root_card J hp).2, hkQ, hseam, ?_⟩
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hfields := wickEightTracedFieldSum_le_gaugeSum hJ hdeg hd hM S hr f hf hboundary hlower
  have hg := wickEightGaugeSum_le J hp (zero_le_one.trans hd) hc₁ hc₂ f hf h₁ h₂
  refine (lintegral_deletionSharpActivity_fourth_le_tracedFieldSum hD hq hq₁ h B S r hr a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (16 * ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1)) *
        ((64 * (1 / 4 : ℝ) ^ (S.card - 1)) * wickEightGaugeSum J D f S *
          ((D : ℝ)⁻¹ ^ 2) ^ supportBoundaryCount Q S * (M ^ 2) ^ lost) :=
      mul_le_mul_of_nonneg_left hfields (by positivity)
    _ ≤ (16 * ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1)) *
        ((64 * (1 / 4 : ℝ) ^ (S.card - 1)) *
          ((∑ τ ∈ wickEightSpinStates, wickEightGaugeSite f τ) * c₁ ^ k * c₂ ^ (S.card - 1 - k)) *
          ((D : ℝ)⁻¹ ^ 2) ^ supportBoundaryCount Q S * (M ^ 2) ^ lost) := by
      gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_pow, ← pow_mul]; ring

end PEPSProofs.ReadoutBorn
