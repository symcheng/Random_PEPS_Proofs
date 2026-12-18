import PEPSProofs.FrontierInitialBound
import PEPSProofs.UniformFrontierCertificate

/-! The exact Haar factor of the root and the certified spectator product
used in the scalar part of a contact deletion. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem mem_selectedEndpoints_iff_profile_pos (c : Cut G) (v : V) :
    v ∈ c.selectedEndpoints ↔ 0 < (c.profile v).1 := by
  refine ⟨c.selectedEndpoints_profile_pos v, fun h ↦ ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  exact (c.mem_selectedEndpoints v).2 ⟨w, mem_selectedAt.mp hw⟩

private theorem cutHaarEndpoint_factor (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (c.cutHaarEndpoint p hp v).factor = haarAt p (c.profile v.val.val).1 (c.profile v.val.val).2 := by
  simp only [cutHaarEndpoint, cutHaarEndpointAt, FrontierHaar.Endpoint.ofBasis,
    FrontierHaar.Endpoint.factor, FrontierHaar.Endpoint.Dim, haarAt, bathRows, allRows,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  norm_num1
  rfl

/-- The boundary integral charges the actual Haar factor at each selected
site, prior to any rational upper bounds. -/
theorem cutHaarList_factor_eq_prod (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :
    FrontierHaar.boundaryFactor (c.cutHaarList p hp) =
      ∏ v ∈ c.selectedEndpoints, haarAt p (c.profile v).1 (c.profile v).2 := by
  let f (v : V) := haarAt p (c.profile v).1 (c.profile v).2
  let e : c.AugmentedSite c.selectedEndpoints ≃ c.selectedEndpoints := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun v := ⟨⟨v.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ v.property)⟩, v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [FrontierHaar.boundaryFactor, cutHaarList, cutHaarListAt, haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  change (∏ j, (c.cutHaarEndpoint p hp (c.selectedSiteOrder j)).factor) =
    ∏ v ∈ c.selectedEndpoints, f v
  rw [c.selectedSiteOrder.prod_comp (fun v ↦ (c.cutHaarEndpoint p hp v).factor)]
  calc
    _ = ∏ v : c.AugmentedSite c.selectedEndpoints, f (e v).val := by
      apply Finset.prod_congr rfl
      intro v _
      exact c.cutHaarEndpoint_factor p hp v
    _ = ∏ v : c.selectedEndpoints, f v.val := e.prod_comp fun v ↦ f v.val
    _ = _ := Finset.prod_coe_sort _ f

/-- The spectator weights cancel exactly with their denominators in the Haar
ratios. Sites without selected legs have weight one. -/
theorem spectatorWeight_mul_haarProduct_eq_prod (c : Cut G) (x : V) :
    c.spectatorWeight x * c.spectatorHaarProduct x =
      ∏ v ∈ c.spectatorSites x, haar (c.profile v).1 (c.profile v).2 := by
  have hw : c.spectatorWeight x = ∏ v ∈ c.spectatorSites x, c.siteWeight v := by
    unfold spectatorWeight
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro v hv hnot
    have hs : ¬ 0 < (c.profile v).1 := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hv, hs⟩)
    rw [siteWeight, Nat.eq_zero_of_not_pos hs]
    rfl
  rw [hw, spectatorHaarProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have h : c.siteWeight v ≠ 0 := (weight_pos _ _).ne'
  unfold haarRatio
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

/-- Keep the exact root factor and bound each spectator factor at physical
dimension two. The rational weights used in the deletion bound give the
same spectator product after cancellation. -/
theorem cutHaarList_factor_le_root_spectators (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (x : V) (hsel : 0 < (c.profile x).1) :
    FrontierHaar.boundaryFactor (c.cutHaarList p hp) ≤
      haarAt p (c.profile x).1 (c.profile x).2 *
        ((c.spectatorWeight x : ℝ) * (c.spectatorHaarProduct x : ℝ)) := by
  have hx := (c.mem_selectedEndpoints_iff_profile_pos x).2 hsel
  let f (v : V) := haarAt p (c.profile v).1 (c.profile v).2
  have hSpectators : c.selectedEndpoints.erase x = c.spectatorSites x := by
    ext v
    simp [spectatorSites, c.mem_selectedEndpoints_iff_profile_pos]
  have hprod : (∏ v ∈ c.selectedEndpoints, f v) = f x * ∏ v ∈ c.spectatorSites x, f v := by
    rw [← hSpectators, mul_comm (f x), Finset.prod_erase_mul _ _ hx]
  let endpoint : c.AugmentedSite c.selectedEndpoints := ⟨⟨x, c.root_not_removed x hsel⟩, hx⟩
  have hRoot : 0 ≤ f x := by
    exact (c.cutHaarEndpoint p hp endpoint).factor_nonneg.trans_eq (c.cutHaarEndpoint_factor p hp endpoint)
  rw [c.cutHaarList_factor_eq_prod p hp, show (∏ v ∈ c.selectedEndpoints, f v) = _ from hprod]
  change f x * (∏ v ∈ c.spectatorSites x, f v) ≤
    f x * ((c.spectatorWeight x : ℝ) * (c.spectatorHaarProduct x : ℝ))
  apply mul_le_mul_of_nonneg_left _ hRoot
  rw [← Rat.cast_mul, c.spectatorWeight_mul_haarProduct_eq_prod x, Rat.cast_prod]
  apply Finset.prod_le_prod₀
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    let e : c.AugmentedSite c.selectedEndpoints :=
      ⟨⟨v, c.root_not_removed v hv'⟩, (c.mem_selectedEndpoints_iff_profile_pos v).2 hv'⟩
    exact (c.cutHaarEndpoint p hp e).factor_nonneg.trans_eq (c.cutHaarEndpoint_factor p hp e)
  · intro v hv
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [← (charges_at_two (c.profile v).1 (c.profile v).2).1]
    exact (charges_decrease le_rfl hpr (Finset.mem_filter.mp hv).2 (c.profile v).2).1

private theorem cutHaarEndpoint_factorAt (c : Cut G) (D p : ℕ) [NeZero D] (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (c.cutHaarEndpointAt D p hp v).factor =
      (UniformFrontier.haar D p (c.profile v.val.val).1 (c.profile v.val.val).2 : ℝ) := by
  have hD : 1 ≤ D ^ 2 := one_le_pow₀ (NeZero.pos D)
  simp only [cutHaarEndpointAt, FrontierHaar.Endpoint.ofBasis, FrontierHaar.Endpoint.factor,
    FrontierHaar.Endpoint.Dim, UniformFrontier.haar, UniformFrontier.bathRows, UniformFrontier.allRows,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hD, Nat.cast_one]

/-- The weighted boundary calculation uses the exact product of local
Haar factors at the given physical and bond dimensions. -/
theorem cutHaarList_factor_eq_prodAt (c : Cut G) (D p : ℕ) [NeZero D] (hp : 2 ≤ p) :
    FrontierHaar.boundaryFactor (c.cutHaarListAt D p hp) =
      ∏ v ∈ c.selectedEndpoints, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ) := by
  let f (v : V) := (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)
  let e : c.AugmentedSite c.selectedEndpoints ≃ c.selectedEndpoints := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun v := ⟨⟨v.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ v.property)⟩, v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [FrontierHaar.boundaryFactor, cutHaarListAt, haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  change (∏ j, (c.cutHaarEndpointAt D p hp (c.selectedSiteOrder j)).factor) =
    ∏ v ∈ c.selectedEndpoints, f v
  rw [c.selectedSiteOrder.prod_comp (fun v ↦ (c.cutHaarEndpointAt D p hp v).factor)]
  calc
    _ = ∏ v : c.AugmentedSite c.selectedEndpoints, f (e v).val :=
      Finset.prod_congr rfl (fun v _ ↦ c.cutHaarEndpoint_factorAt D p hp v)
    _ = ∏ v : c.selectedEndpoints, f v.val := e.prod_comp fun v ↦ f v.val
    _ = _ := Finset.prod_coe_sort _ f

theorem cutHaarList_factor_eq_root_spectatorsAt (c : Cut G) (D p : ℕ) [NeZero D] (hp : 2 ≤ p)
    (x : V) (hsel : 0 < (c.profile x).1) :
    FrontierHaar.boundaryFactor (c.cutHaarListAt D p hp) =
      (UniformFrontier.haar D p (c.profile x).1 (c.profile x).2 : ℝ) *
        ∏ v ∈ c.spectatorSites x, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ) := by
  have hx := (c.mem_selectedEndpoints_iff_profile_pos x).2 hsel
  let f (v : V) := (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)
  have hSpectators : c.selectedEndpoints.erase x = c.spectatorSites x := by
    ext v
    simp [spectatorSites, c.mem_selectedEndpoints_iff_profile_pos]
  rw [c.cutHaarList_factor_eq_prodAt D p hp]
  change (∏ v ∈ c.selectedEndpoints, f v) = f x * ∏ v ∈ c.spectatorSites x, f v
  rw [← hSpectators, mul_comm (f x), Finset.prod_erase_mul _ _ hx]

end PEPSProofs.FrontierFive.Cut
