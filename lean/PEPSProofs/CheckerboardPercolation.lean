import PEPSProofs.BornSupportPercolation
import PEPSProofs.DenseBathSupportWeight
import PEPSProofs.ReadoutSupportTail

/-! The component of an open root under site percolation gives a second
way to sum the same area and perimeter weights on the finite torus. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- The actual induced connected set is exactly the root component
when the root is inserted into the punctured support. -/
theorem component {v : TV} {n : ℕ} (S : RootedTorusSupport v n) :
    S.val ∈ exteriorRootComponents Γ ∅ v := by
  have hv := S.property.1
  have hconn := S.property.2.2
  have he : insert v (S.val.erase v) = S.val := Finset.insert_erase hv
  rw [mem_exteriorRootComponents]
  refine ⟨hv, ?_, fun hs ↦ Finset.notMem_empty _ (hs hv)⟩
  ext w
  rw [mem_replicaRootComponent]
  constructor
  · rintro ⟨hw, _⟩
    rwa [he] at hw
  intro hw
  rw [← he] at hconn hw
  exact ⟨hw, hconn.preconnected _ _⟩

/-- Outside vertices cost one closed-site factor even if several
outgoing edges reach the same vertex. -/
theorem site_mass (v : TV) (n : ℕ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hat : a + t ≤ 1) :
    (∑ S : RootedTorusSupport v n, a ^ n * t ^ supportBoundaryCount Γ S.val) ≤ 1 := by
  have ha₁ : a ≤ 1 := by linarith
  have ht₁ : t ≤ 1 := by linarith
  have ht' : t ≤ 1 - a := by linarith
  refine le_trans ?_ (rootComponents_percolation_sum_le_one (G := Γ) ∅ v ha ha₁)
  refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    ?_ ?_ (fun _ _ _ ↦
      mul_nonneg (pow_nonneg ha _) (pow_nonneg (sub_nonneg.mpr ha₁) _))
  · intro T hT
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
    exact component S
  intro S _
  apply mul_le_mul _ _ (pow_nonneg ht _) (pow_nonneg ha _)
  · rw [S.property.2.1]
    exact pow_le_pow_of_le_one ha ha₁ (Nat.sub_le _ _)
  exact (pow_le_pow_of_le_one ht ht₁ (neighborhoodRing_card_le Γ S.val)).trans
    (pow_le_pow_left₀ ht ht' _)

/-- The same summable finite-size majorant applies with base x/a
whenever every perimeter edge can pay the vacancy probability. -/
theorem site_tail {a x t H ρ : ℝ} (ha : 0 < a) (hx : 0 < x) (ht : 0 ≤ t)
    (hat : a + t ≤ 1) (hH : 1 ≤ H) (hρ : x / a < ρ) (hρ₁ : ρ < 1) :
    DenseBathTail x t H ρ := by
  obtain ⟨L₀, C, hC, h⟩ := contourSupportTail (div_pos hx ha) hρ hρ₁ hH
  refine ⟨L₀, C, hC, ?_⟩
  intro L _ _ _ v R sizes hL hR
  refine le_trans ?_ (h L R sizes hL hR)
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  let c := (x / a * H ^ ((L : ℝ)⁻¹)) ^ n
  have hc : 0 ≤ c := by unfold c; positivity
  have hfactor : H ^ ((n : ℝ) / L) * x ^ n = c * a ^ n := by
    unfold c
    rw [← mul_pow, mul_right_comm (x / a), div_mul_cancel₀ _ ha.ne', mul_pow,
      ← Real.rpow_mul_natCast hH₀.le, div_eq_mul_inv (n : ℝ), mul_comm (L : ℝ)⁻¹,
      mul_comm (x ^ n)]
  simp_rw [hfactor, mul_assoc]
  rw [← Finset.mul_sum]
  have h₁ : 1 ≤ contourPrefactor n := by
    unfold contourPrefactor
    exact one_le_pow₀ (by simp)
  exact (mul_le_of_le_one_right hc (site_mass v n ha.le ht hat)).trans
    (le_mul_of_one_le_left hc h₁)

end PEPSProofs.ReadoutBorn.CheckerboardProfile
