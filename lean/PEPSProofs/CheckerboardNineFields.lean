import PEPSProofs.CheckerboardNinePeeling
import PEPSProofs.ReadoutWickEightGaugeBoundary
import PEPSProofs.ReadoutWickFieldPeeling
import PEPSProofs.ReadoutDeletionTorusOrder
import PEPSProofs.BornTiltSupportSecondMoment
import TNLean.PEPS.TorusNativeOrientation

/-! Measured and unmeasured spins on a connected torus support.
One actual crossing costs d⁻¹. The coarser factor 16 is paid only
for internal edges cut by the planar lift. -/

open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem crossing {d : ℝ} (hd : 9 ≤ d) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    wickSpinEdgeWeight d σ 1 ≤ d⁻¹ * gauge σ := by
  have hl := wickSpinLength_pos_of_mem σ hσ
  rw [wickSpinEdgeWeight, wickSpinDistance, mul_one, wickSpinLength_inv,
    show wickSpinLength σ = 1 + (wickSpinLength σ - 1) by omega, pow_add, pow_one]
  exact mul_le_mul_of_nonneg_left (boundary hd hσ).1 (by positivity)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem physical_product (S K : Finset V) (a : K → Fin 2)
    (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
    (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) =
      ∏ x ∈ S, (rank K x : ℝ)⁻¹ ^ wickSpinLength (σ x) := by
  obtain ⟨_, _, hout⟩ := Finset.mem_filter.mp hσ
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun x _ hx ↦ by
    simp [hout x hx, wickSpinLength])]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ K <;> simp [rank, bornSupportOutcome, bornSupportRowCount, hx]

theorem field_le {d : ℝ} (hd : 9 ≤ d) (hHG : H ≤ G)
    (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (S K : Finset V) (a : K → Fin 2) (σ : V → WickSpin) (hσ : σ ∈ wickSupportFields S) :
    (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight G d σ ≤
      d⁻¹ ^ supportBoundaryCount G S *
        (16 ^ (wickLostInteriorEdges G H S).card *
          ((∏ x ∈ S, site (rank K x) (σ x)) * supportEdgeProduct H (fun x y ↦ edge d (σ x) (σ y)) S)) := by
  rw [physical_product S K a σ hσ]
  obtain ⟨_, hin, hout⟩ := Finset.mem_filter.mp hσ
  have he := wickGraphSpinWeight_le_gauged_of_boundary hHG hdeg (by linarith : 1 ≤ d)
    (by norm_num : (1 : ℝ) ≤ 4) S gauge gauge_pos σ
    (fun x hx ↦ crossing hd (hin x hx))
    (fun x _ ↦ by simpa only [one_div] using gauge_lower (σ x)) hout
  rw [show (4 : ℝ) ^ 2 = 16 by norm_num] at he
  refine (mul_le_mul_of_nonneg_left he (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
  simp only [site, Finset.prod_mul_distrib, edge]
  ac_rfl

theorem field_sum {d : ℝ} (hd : 9 ≤ d) (hHG : H ≤ G)
    (hdeg : ∀ x, Fintype.card (IncidentEdge G x) = 4)
    (K : Finset V) (a : K → Fin 2) (S : Finset V) (v : V) (hv : v ∈ S) (hvK : v ∈ K)
    {k : ℕ} (order : RootedPeeling H v S k) :
    (∑ σ ∈ wickSupportFields S,
      (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight G d σ) ≤
      d⁻¹ ^ supportBoundaryCount G S * (16 ^ (wickLostInteriorEdges G H S).card *
        (21 * (price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card * ratio ^ (k + 1)))) := by
  let W (σ : V → WickSpin) := (∏ x ∈ S, site (rank K x) (σ x)) *
    supportEdgeProduct H (fun x y ↦ edge d (σ x) (σ y)) S
  let C := price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card * ratio ^ (k + 1)
  have hm : ∀ σ ∈ wickSupportFields S, σ v ∈ wickSpinStates :=
    fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.1 v hv
  have hs : (∑ σ ∈ wickSupportFields S, W σ) ≤ 21 * C := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → WickSpin ↦ σ v) hm]
    refine le_trans (b := ∑ _ ∈ wickSpinStates, C) (Finset.sum_le_sum fun t ht ↦ ?_) ?_
    · rw [sum_wickSupportFields_fixed_root W S hv ht]
      exact total H hd hvK order ht
    simp [wickSpinStates_card, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum fun σ hσ ↦ field_le hd hHG hdeg S K a σ hσ) ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)

/-- A length-one marked spin need not pay two discounts. The one
remaining factor is absorbed in the uniform constant 47/2. -/
theorem boundary_price {k b m : ℕ} (h : 2 * m + b = 2 * k + 4) :
    21 * ratio ^ (k + 1) ≤ 47 / 2 * ratio ^ ((b : ℝ) / 2) := by
  have hpow : ratio ^ (k + 2) ≤ ratio ^ ((b : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge ratio_bounds.1 ratio_bounds.2.1
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : b ≤ (k + 2) * 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 47 / 2))
  rw [pow_succ ratio (k + 1), mul_comm _ ratio, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [ratio, price, rowNumerator])
    (pow_nonneg ratio_bounds.1.le _)

theorem seam {n L k b m : ℕ} (hL : 0 < L) (h : 2 * m + b = 2 * k + 4)
    (hk : (2 * k + 4) * L ≤ b * L + 4 * n) :
    (16 : ℝ) ^ m ≤ 16 ^ (2 * (n : ℝ) / L) := by
  have hcut : m * L ≤ 2 * n := by
    rw [← h, Nat.add_mul, Nat.mul_assoc] at hk
    omega
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact (le_div_iff₀ (by positivity : 0 < (L : ℝ))).mpr (by exact_mod_cast hcut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem torus_fields {d : ℝ} (hd : 9 ≤ d) (K : Finset TV) (a : K → Fin 2)
    (S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) :
    let b := supportBoundaryCount Γ S
    (∑ σ ∈ wickSupportFields S,
      (∏ x, ((bornSupportRowCount (bornSupportOutcome K a x) : ℝ)⁻¹) ^ wickSpinLength (σ x)) *
        wickGraphSpinWeight Γ d σ) ≤
      47 / 2 * (d⁻¹ ^ b * (ratio ^ ((b : ℝ) / 2) * 16 ^ (2 * (S.card : ℝ) / L)) *
        (price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card)) := by
  intro b
  obtain ⟨J, dec, k, hJ, order, hk⟩ := torus_rootedDeletionPeeling S ⟨v, hv⟩ hS
  let _ : DecidableRel J.Adj := dec
  have hdeg (x : TV) : Fintype.card (IncidentEdge Γ x) = 4 := by
    rw [TNLean.PEPS.card_incidentEdge]
    exact torus_degree_four x
  have he : TNLean.PEPS.instDecidableEqTorusVertex L L = (fun a b : TV ↦ LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  have ho : @RootedPeeling TV LinearOrder.toDecidableEq J dec v S k :=
    (congrArg (fun f ↦ @RootedPeeling TV f J dec v S k) he) ▸ order
  have hc := twice_wickLostInteriorEdges_add_boundary hJ hdeg ho
  have hb := congrArg (fun f : DecidableEq TV ↦ @supportBoundaryCount TV _ f Γ _ S) he
  have hf := congrArg (fun f : DecidableEq TV ↦
    @SDiff.sdiff (Finset TV) (@Finset.instSDiff _ f) S K) he
  rw [hb] at hk
  refine (field_sum hd hJ hdeg K a S v hv hvK ho).trans ?_
  dsimp only [b]
  rw [hb, hf]
  let _ : DecidableEq TV := LinearOrder.toDecidableEq
  have hR := ratio_bounds.1
  have hP : 0 < price 2 := by norm_num [price, rowNumerator]
  have h := mul_le_mul (boundary_price hc) (seam (NeZero.pos L) hc hk)
    (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d⁻¹ ^ supportBoundaryCount Γ S))
    (by positivity : 0 ≤ price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card)).trans_eq ?_) <;> ac_rfl

end PEPSProofs.ReadoutBorn.CheckerboardNine
