import PEPSProofs.UniformFrontierCharges
import PEPSProofs.FrontierInitialObservable
import PEPSProofs.LargeBondFrontierCertificate
import PEPSProofs.UniformFrontierRecursion

/-! Bound the initial same-draw Gaussian sector moment by the deletion weights. -/

open scoped BigOperators

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

theorem cutHaarEndpointAt_factor_eq [NeZero D] (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (c.cutHaarEndpointAt D p hp v).factor = (UniformFrontier.haar D p (c.profile v.val.val).1 (c.profile v.val.val).2 : ℝ) := by
  have hD : 1 ≤ D ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne D))
  simp [cutHaarEndpointAt, FrontierHaar.Endpoint.ofBasis, FrontierHaar.Endpoint.factor,
    FrontierHaar.Endpoint.Dim, UniformFrontier.haar, UniformFrontier.allRows, UniformFrontier.bathRows, Nat.cast_sub hD]

theorem cutHaarListAt_factor_eq [NeZero D] (c : Cut G) (p : ℕ) (hp : 2 ≤ p) :
    FrontierHaar.boundaryFactor (c.cutHaarListAt D p hp) =
      ∏ v ∈ c.selectedEndpoints, (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ) := by
  let F (v : V) := (UniformFrontier.haar D p (c.profile v).1 (c.profile v).2 : ℝ)
  let e : c.AugmentedSite c.selectedEndpoints ≃ c.selectedEndpoints := {
    toFun v := ⟨v.val.val, v.property⟩,
    invFun v := ⟨⟨v.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ v.property)⟩, v.property⟩,
    left_inv v := rfl,
    right_inv v := rfl }
  rw [FrontierHaar.boundaryFactor, cutHaarListAt, haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  change (∏ j, (c.cutHaarEndpointAt D p hp (c.selectedSiteOrder j)).factor) = ∏ v ∈ c.selectedEndpoints, F v
  rw [c.selectedSiteOrder.prod_comp (fun v ↦ (c.cutHaarEndpointAt D p hp v).factor)]
  simp_rw [cutHaarEndpointAt_factor_eq]
  exact (e.prod_comp (fun v ↦ F v.val)).trans (Finset.prod_coe_sort _ F)

theorem selectedLegCount_eq_sum (c : Cut G) :
    c.selected.card = ∑ v ∈ c.selectedEndpoints, (c.profile v).1 := by
  have hf : (c.selected : Set (V × V)).MapsTo Prod.fst c.selectedEndpoints := by
    intro e he
    exact Finset.mem_image_of_mem _ he
  rw [Finset.card_eq_sum_card_fiberwise hf]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  symm
  apply Finset.card_image_of_injOn
  intro e he f hf h
  exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) h

end PEPSProofs.FrontierFive.Cut

namespace PEPSProofs.UniformFrontier

theorem haar_le_inv_physical {D p o : ℕ} (hD : 2 ≤ D) (hp : 2 ≤ p) (ho : 0 < o) (c : ℕ) :
    haar D p o c ≤ 1 / (p : ℚ) := by
  let a := bathRows D p c
  let b : ℚ := (D : ℚ) ^ o
  have hDq : (2 : ℚ) ≤ D := by exact_mod_cast hD
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hD1 : (1 : ℚ) ≤ D := by linarith
  have hp0 : (0 : ℚ) < p := by linarith
  have ha : (p : ℚ) ≤ a := by
    exact le_mul_of_one_le_right hp0.le (one_le_pow₀ hD1)
  have ha2 : (2 : ℚ) ≤ a := hpq.trans ha
  have ha0 : 0 < a := by linarith
  have hab : 1 < a * b := by
    have hb : 1 ≤ b := one_le_pow₀ hD1
    exact (by linarith : (1 : ℚ) < a).trans_le (le_mul_of_one_le_right ha0.le hb)
  have hnat : (D ^ 2 - 1) ^ o + 1 ≤ (D ^ 2) ^ o := by
    have hx : D ^ 2 - 1 < D ^ 2 := Nat.sub_lt (pow_pos (by omega) _) (by decide)
    exact Nat.succ_le_of_lt (pow_lt_pow_left₀ hx (by omega) ho.ne')
  have hq := (show ((D ^ 2 - 1) ^ o + 1 : ℕ) ≤ (D ^ 2) ^ o from hnat)
  have hcast : (((D ^ 2 - 1) ^ o + 1 : ℕ) : ℚ) ≤ (((D ^ 2) ^ o : ℕ) : ℚ) := by exact_mod_cast hq
  have hDsq : 1 ≤ D ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  push_cast [Nat.cast_sub hDsq] at hcast
  rw [← pow_mul, mul_comm 2 o, pow_mul] at hcast
  have hg : ((D : ℚ) ^ 2 - 1) ^ o + 1 ≤ b ^ 2 := hcast
  have hw := mul_le_mul_of_nonneg_left hg (sq_nonneg a)
  have ha_sq : 1 ≤ a ^ 2 := by nlinarith
  calc
    _ ≤ 1 / a := by
      change a * ((D : ℚ) ^ 2 - 1) ^ o / ((a * b) ^ 2 - 1) ≤ 1 / a
      apply (div_le_div_iff₀ (by nlinarith) ha0).2
      nlinarith only [hw, ha_sq]
    _ ≤ _ := one_div_le_one_div_of_le hp0 ha

end PEPSProofs.UniformFrontier

namespace PEPSProofs.FrontierFive.Cut

open UniformFrontier

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} [NeZero D]

/-- The initial Gaussian mean is bounded by the reference weight at every cut size. -/
theorem gaussianErrorMean_initial_reference (b : Reference) (hp : b.physical ≤ p)
    (hdegree : ∀ v, G.degree v = 4) (c : Cut G) (U U' : Finset V) :
    c.gaussianErrorMean (D := b.bond) (p := p) U U' ≤ 40 * (b.weight c.selected.card : ℝ) := by
  let _ : NeZero b.bond := ⟨by cases b <;> decide⟩
  have hp₃ : 3 ≤ p := (show 3 ≤ b.physical by cases b <;> decide).trans hp
  have hD : 2 ≤ b.bond := by cases b <;> decide
  by_cases hzero : c.selected.card = 0
  · rw [c.gaussianErrorMean_empty (by omega) U U' (Finset.card_eq_zero.mp hzero), hzero, b.weight_zero]
    norm_num
  have hhaar (v : V) (hv : v ∈ c.selectedEndpoints) :
      UniformFrontier.haar b.bond p (c.profile v).1 (c.profile v).2 ≤ tailRatio ^ (c.profile v).1 := by
    have hpos := c.selectedEndpoints_profile_pos v hv
    have hmax : (c.profile v).1 ≤ 4 := by
      have h := c.profile_fresh_sum v
      rw [hdegree v] at h
      omega
    calc
      _ ≤ 1 / (p : ℚ) := haar_le_inv_physical hD (by omega) hpos _
      _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp₃)
      _ ≤ tailRatio ^ 4 := by norm_num [tailRatio]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num [tailRatio]) (by norm_num [tailRatio]) hmax
  have hF : FrontierHaar.boundaryFactor (c.cutHaarListAt b.bond p (by omega)) ≤
      ((tailRatio ^ c.selected.card : ℚ) : ℝ) := by
    rw [c.cutHaarListAt_factor_eq p (by omega), c.selectedLegCount_eq_sum, ← Finset.prod_pow_eq_pow_sum, Rat.cast_prod]
    exact Finset.prod_le_prod₀ (fun v hv ↦ Rat.cast_nonneg.mpr
      (UniformFrontier.haar_nonneg hD (by omega) (c.selectedEndpoints_profile_pos v hv) _))
      (fun v hv ↦ by exact_mod_cast hhaar v hv)
  have hw : ((tailRatio ^ c.selected.card : ℚ) : ℝ) ≤ 10 * (b.weight c.selected.card : ℝ) := by
    exact_mod_cast (b.weight_bounds (by omega)).2.2
  refine (c.gaussianErrorMean_initial p (by omega) U U').trans ?_
  exact (mul_le_mul_of_nonneg_left (hF.trans hw) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

theorem gaussianErrorMean_initial_large (hD : 6 ≤ D) (hp : 2 ≤ p) (c : Cut G) (U U' : Finset V) :
    c.gaussianErrorMean (D := D) (p := p) U U' ≤ 4 *
      (∏ v ∈ c.selectedEndpoints, (LargeBondFrontier.weight D (c.profile v).1 (c.profile v).2 : ℝ)) := by
  refine (c.gaussianErrorMean_initial p hp U U').trans ?_
  rw [c.cutHaarListAt_factor_eq p hp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.prod_le_prod₀ (fun v hv ↦ Rat.cast_nonneg.mpr
    (LargeBondFrontier.haar_nonneg hD hp (c.selectedEndpoints_profile_pos v hv) _)) (fun v hv ↦ ?_)
  have h := LargeBondFrontier.haar_le_rate hD hp (c.selectedEndpoints_profile_pos v hv) (c.profile v).2
  have hw := (LargeBondFrontier.weight_pos (by omega : 0 < D) (c.profile v).1 (c.profile v).2).le
  exact_mod_cast h.trans (mul_le_of_le_one_left hw (by norm_num [LargeBondFrontier.rate]))

end PEPSProofs.FrontierFive.Cut
