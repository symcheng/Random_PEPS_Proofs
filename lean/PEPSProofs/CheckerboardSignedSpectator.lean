import PEPSProofs.CheckerboardSignedGraphIntegral
import PEPSProofs.CheckerboardWardSpectator

/-! Compare the actual mixed Haar factor with the spectator factor in the torus recursion. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierHaar CheckerboardStar

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (H : Finset V)

theorem cbSigned_haar_row (o t : ℕ) (ho : 0 < o) :
    haar false o t ≤ haar true o t := by
  have h : 1 < 6 ^ (o + t) := one_lt_pow₀ (by decide) (by omega)
  have h₁ : 1 ≤ (6 ^ (o + t)) ^ 2 := by exact one_le_pow₀ h.le
  have h₂ : 1 ≤ (2 * 6 ^ (o + t)) ^ 2 := one_le_pow₀ (by omega)
  simp only [haar, rows, physicalRows, ite_eq_right ho.ne', Bool.false_eq_true, ite_false,
    ite_true, one_mul, Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]
  have hq : (1 : ℚ) < 6 ^ (o + t) := by exact_mod_cast h
  have hp : 0 < ((6 : ℚ) ^ (o + t)) ^ 2 - 1 := by nlinarith
  have hf : 0 < (2 * (6 : ℚ) ^ (o + t)) ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ hf hp]
  have hm : 2 * (((6 : ℚ) ^ (o + t)) ^ 2 - 1) ≤ (2 * 6 ^ (o + t)) ^ 2 - 1 := by nlinarith
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℚ) ≤ 6 ^ t * 35 ^ o))

private abbrev Site (c : Cut G) (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

theorem cbSigned_spectator_endpoint {p : ℕ} (hp : 2 ≤ p) (v : Site c x) :
    (checkerboardMixedHaarEndpointAt c x H (by decide : 1 < 6) hp v).factor ≤
      (endpointHaar c (fun y ↦ decide (y ∈ H)) v.val.val : ℝ) := by
  have hv : v.val.val ∈ c.selectedEndpoints.erase x := by
    rw [← checkerboardSpectatorCut_endpoints]
    exact v.property
  have ho := c.selectedEndpoints_profile_pos _ (Finset.mem_of_mem_erase hv)
  unfold checkerboardMixedHaarEndpointAt endpointHaar
  dsimp only
  split
  · rename_i hm
    rw [decide_eq_true hm]
    refine (checkerboard_starting_factor _ true (c.profile v.val.val).2 ho ?_).1.le
    simp [checkerboardSharpHaarEndpointAt, Endpoint.ofBasis, physicalRows]
    rfl
  · rename_i hm
    rw [decide_eq_false hm]
    exact checkerboard_starting_white_price hp c _

theorem cbSigned_spectator_product {p : ℕ} (hp : 2 ≤ p) :
    boundaryFactor (checkerboardMixedHaarList c x H (by decide : 1 < 6) hp) ≤
      cbWardSpectatorFactor c (fun y ↦ decide (y ∈ H)) x := by
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  have hs : S = spectators c x := checkerboardSpectatorCut_endpoints c x
  have hn (v : S) : v.val ∉ (c.fullDeletion x).removed := by
    have hv : v.val ∈ c.selectedEndpoints.erase x := by
      rw [← checkerboardSpectatorCut_endpoints]
      exact v.property
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    have h := c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hv)
    change v.val ∉ insert x c.removed
    simp [hne, h]
  let e : Site c x ≃ S := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun v := ⟨⟨v.val, hn v⟩, v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let f := checkerboardMixedHaarEndpointAt c x H (by decide : 1 < 6) hp
  let w (y : V) : ℝ := (endpointHaar c (fun y ↦ decide (y ∈ H)) y : ℝ)
  rw [checkerboardMixedHaarList, boundaryFactor, FrontierFive.Cut.haarListOfFn_eq,
    List.map_ofFn, List.prod_ofFn, cbWardSpectatorFactor, ← hs]
  refine le_trans (le_of_eq ((Fintype.equivFin (Site c x)).symm.prod_comp (fun v ↦ (f v).factor))) ?_
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ Endpoint.factor_nonneg _)
    (fun v _ ↦ cbSigned_spectator_endpoint c x H hp v)).trans_eq
    ((e.prod_comp (fun v ↦ w v.val)).trans (Finset.prod_coe_sort _ w))

/-- Replacing an unmeasured black spectator by the black tariff can only
increase the product. The root itself is absent from the product. -/
theorem cbSigned_spectator_le {p : ℕ} (hp : 2 ≤ p) (black : V → Bool) (hH : ∀ v ∈ H, black v = true) :
    boundaryFactor (checkerboardMixedHaarList c x H (by decide : 1 < 6) hp) ≤
      cbWardSpectatorFactor c black x := by
  refine le_trans (cbSigned_spectator_product c x H hp) ?_
  refine Finset.prod_le_prod₀ (fun y _ ↦ ?_) (fun y hy ↦ ?_)
  · exact_mod_cast endpointHaar_nonneg c (fun v ↦ decide (v ∈ H)) y
  have ho := c.selectedEndpoints_profile_pos y (Finset.mem_of_mem_erase hy)
  simp only [endpointHaar]
  by_cases hm : y ∈ H
  · simp only [hH y hm, decide_eq_true hm, le_refl]
  rw [decide_eq_false hm]
  cases black y
  · exact le_rfl
  exact_mod_cast cbSigned_haar_row _ _ ho

end PEPSProofs.ReadoutBorn
