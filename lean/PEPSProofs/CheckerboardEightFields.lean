import PEPSProofs.CheckerboardEightEndpoints
import PEPSProofs.CheckerboardNineFields

/-! The four-replica field sum with a physical rank lower bound for each color. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (IncidentEdge)

variable {V : Type*} [Fintype V] [LinearOrder V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

theorem crossing {D : ℝ} (hD : 8 ≤ D) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    wickSpinEdgeWeight D σ 1 ≤ D⁻¹ * boundary σ := by
  have h := wickSpinLength_pos_of_mem σ hσ
  rw [wickSpinEdgeWeight, wickSpinDistance, mul_one, wickSpinLength_inv,
    show wickSpinLength σ = 1 + (wickSpinLength σ - 1) by omega, pow_add, pow_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hD) _) (by positivity)

theorem physical_le (S K : Finset V) (a : K → Fin 2) (color : V → Fin 2)
    (hK : ∀ x ∈ K, color x = 0) (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
    (∏ x, (bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹ ^ wickSpinLength (σ x)) ≤
      ∏ x ∈ S, (rank (color x) : ℝ)⁻¹ ^ wickSpinLength (σ x) := by
  rw [CheckerboardNine.physical_product S K a σ hσ]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun x _ ↦ ?_
  have hr : rank (color x) ≤ CheckerboardNine.rank K x := by
    by_cases hx : x ∈ K
    · simp [rank, CheckerboardNine.rank, hx, hK x hx]
    simp only [rank, CheckerboardNine.rank, ite_eq_right hx]
    omega
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by exact_mod_cast rank_pos (color x)) (by exact_mod_cast hr)) _

def fieldWeight (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (S : Finset V) (D : ℝ) (color : V → Fin 2) (σ : V → WickSpin) : ℝ :=
  (∏ x ∈ S, site (color x) (supportDegree G S x) (σ x)) *
    supportEdgeProduct J (fun x y ↦ edge D (color x, σ x) (color y, σ y)) S

theorem field_le {D : ℝ} (hD : 8 ≤ D) (hJ : J ≤ G) (S K : Finset V)
    (hd : ∀ x, supportDegree G S x ≤ 4) (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (a : K → Fin 2) (color : V → Fin 2) (hK : ∀ x ∈ K, color x = 0)
    (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
    (∏ x, (bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹ ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight G D σ ≤
      D⁻¹ ^ supportBoundaryCount G S * 4096 ^ (wickLostInteriorEdges G J S).card *
        fieldWeight G J S D color σ := by
  obtain ⟨_, hin, hout⟩ := Finset.mem_filter.mp hσ
  have he := wickGraphSpinWeight_le_gauged_of_boundary hJ hdeg (by linarith : 1 ≤ D)
    (by norm_num : (1 : ℝ) ≤ 64) S boundary (by intro t; unfold boundary; positivity) σ
    (fun x hx ↦ crossing hD (hin x hx)) (fun x _ ↦ (boundary_bounds 0 (σ x)).1) hout
  have hg := endpoint_bound (by linarith : 0 ≤ D) hJ S hd color σ
  have ht := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg (by positivity)) (by positivity))
  refine (mul_le_mul (physical_le S K a color hK σ hσ) ht
    (wickGraphSpinWeight_nonneg (by linarith : 0 ≤ D) _) (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
  rw [show (64 : ℝ) ^ 2 = 4096 by norm_num]
  simp only [fieldWeight, site, coeff, Nat.sub_zero, Finset.prod_mul_distrib]
  ac_rfl

theorem sum_tagged (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (S : Finset V) (D : ℝ) (color : V → Fin 2) :
    (∑ σ ∈ wickSupportFields S, fieldWeight G J S D color σ) =
      supportSpinSum J (fun x ↦ choices (color x)) (edge D) (weight G S color) S := by
  let tag (σ : V → WickSpin) : ∀ v ∈ S, Colored := fun v _ ↦ (color v, σ v)
  let forget (τ : ∀ v ∈ S, Colored) (x : V) := (spinAt S τ x).2
  have hs (τ : ∀ v ∈ S, Colored) (hτ : τ ∈ S.pi (fun x ↦ choices (color x))) (x : V) (hx : x ∈ S) :
      (τ x hx).1 = color x ∧ (τ x hx).2 ∈ wickSpinStates :=
    (choices_iff _ _).mp (Finset.mem_pi.mp hτ x hx)
  have he (σ : V → WickSpin) (x : V) (hx : x ∈ S) :
      spinAt S (tag σ) x = (color x, σ x) := by rw [spinAt, dite_eq_left hx]
  unfold supportSpinSum
  refine Finset.sum_nbij' tag forget ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    apply Finset.mem_pi.mpr
    exact fun x hx ↦ (choices_iff _ _).mpr ⟨rfl, (Finset.mem_filter.mp hσ).2.1 x hx⟩
  · intro τ hτ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx
      simpa only [forget, spinAt, dite_eq_left hx] using (hs τ hτ x hx).2
    intro x hx
    simp [forget, spinAt, hx]
  · intro σ hσ
    funext x
    by_cases hx : x ∈ S
    · exact congrArg Prod.snd (he σ x hx)
    simp [forget, spinAt, hx, (Finset.mem_filter.mp hσ).2.2 x hx]
  · intro τ hτ
    funext x hx
    exact Prod.ext (hs τ hτ x hx).1.symm (by simp [tag, forget, spinAt, hx])
  intro σ _
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx ↦ by rw [he σ x hx]; rfl)
    (supportEdgeProduct_congr J S fun x hx y hy ↦ by rw [he σ x hx, he σ y hy])

theorem field_sum (ht : Checked) {D : ℝ} (hD : 8 ≤ D) (hJ : J ≤ G) (S K : Finset V)
    (hd : ∀ x, supportDegree G S x ≤ 4) (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (a : K → Fin 2) (color : V → Fin 2) (hK : ∀ x ∈ K, color x = 0)
    (hc : ∀ x y, G.Adj x y → color y = 1 - color x)
    {r : V} (hr : r ∈ K) {k : ℕ} (hp : RootedPeeling J r S k) :
    (∑ σ ∈ wickSupportFields S,
      (∏ x, (bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹ ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight G D σ) ≤
      D⁻¹ ^ supportBoundaryCount G S * 4096 ^ (wickLostInteriorEdges G J S).card *
        (21 * (∏ x ∈ S, base (color x) (supportDegree G S x)) * extra ^ k) := by
  refine (Finset.sum_le_sum (fun σ hσ ↦ field_le hD hJ S K hd hdeg a color hK σ hσ)).trans ?_
  rw [← Finset.mul_sum, sum_tagged]
  exact mul_le_mul_of_nonneg_left (peel ht hD hJ color hc hd (hK r hr) hp (Finset.Subset.refl _))
    (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardEight
