import PEPSProofs.CheckerboardMixedSpectatorReadout
import PEPSProofs.CheckerboardScaleValues
import PEPSProofs.CheckerboardStarStartingPrices

/-! Scale each selected edge by the colour of its surviving endpoint.
At larger bond dimension the Haar factor of a black endpoint can increase.
For D ≥ 7 and p ≥ 3 the white endpoints can use a smaller weight. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)
open FrontierHaar (Endpoint)
open CheckerboardStar (haar detached endpointHaar startingHaarBound)

variable {D p : ℕ} [NeZero D]

/-- The integer numerator loses at least one unit before division by Dim² − 1. -/
theorem factor_le (E : Endpoint D) (ho : 0 < E.selected) :
    E.factor ≤ 1 / (E.bath : ℝ) := by
  have hdim : 1 < E.Dim := E.dim_gt_one
  have hb : 0 < E.bath := Nat.pos_of_ne_zero fun h ↦ by simp [Endpoint.Dim, h] at hdim
  have hd : 0 < D ^ 2 := pow_pos (NeZero.pos D) _
  have hs : E.bath ^ 2 * (D ^ 2 - 1) ^ E.selected < E.Dim ^ 2 := by
    rw [Endpoint.Dim, mul_pow, pow_right_comm D]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega : D ^ 2 - 1 < D ^ 2) ho.ne') (pow_pos hb _)
  have he : (E.bath : ℝ) ^ 2 * ((D ^ 2 - 1 : ℕ) : ℝ) ^ E.selected + 1 ≤
      (E.Dim : ℝ) ^ 2 := by exact_mod_cast hs
  have h₁ : (1 : ℝ) < E.Dim := by exact_mod_cast hdim
  rw [Endpoint.factor, div_le_div_iff₀ (by nlinarith) (by positivity)]
  linarith only [he]

theorem leg_pos (b : Bool) : 0 < (leg b : ℝ) := by
  cases b <;> norm_num [leg]

/-- Ten profiles per colour. The detached price is used only if all
four legs are already exposed. -/
theorem table : ∀ (b : Bool) (i t : Fin 4), i.val + 1 + t.val ≤ 4 →
    let o := i.val + 1
    let h := 1 / ((minRows b : ℚ) * 7 ^ t.val)
    h ≤ 25 / 28 * leg b ^ o * haar b o t.val ∧
      (o + t.val = 4 → h ≤ 25 / 28 * leg b ^ o * detached b o t.val) := by
  decide +kernel

theorem endpoint_bounds (hD : 7 ≤ D) (b : Bool) (E : Endpoint D) (t : ℕ)
    (ho : 0 < E.selected) (hs : E.selected + t ≤ 4)
    (hb : minRows b * D ^ t ≤ E.bath) :
    E.factor ≤ 25 / 28 * (leg b : ℝ) ^ E.selected * (haar b E.selected t : ℝ) ∧
      (E.selected + t = 4 →
        E.factor * (1 - 1 / (E.Dim : ℝ)) ≤
          25 / 28 * (leg b : ℝ) ^ E.selected * (detached b E.selected t : ℝ)) := by
  have hm : 0 < minRows b := by cases b <;> decide
  have hl : minRows b * 7 ^ t ≤ E.bath :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)) hb
  have hf := (factor_le E ho).trans (one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < (minRows b : ℝ) * 7 ^ t) (by exact_mod_cast hl))
  have ht := table b ⟨E.selected - 1, by omega⟩ ⟨t, by omega⟩ (by dsimp; omega)
  dsimp only at ht
  rw [Nat.sub_add_cancel ho] at ht
  have lift (x : ℚ) (h : 1 / ((minRows b : ℚ) * 7 ^ t) ≤ 25 / 28 * leg b ^ E.selected * x) :
      E.factor ≤ 25 / 28 * (leg b : ℝ) ^ E.selected * x := by
    refine hf.trans ?_
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
  constructor
  · exact lift _ ht.1
  intro he
  refine le_trans (mul_le_of_le_one_right E.factor_nonneg (sub_le_self _ (by positivity))) ?_
  exact lift _ (ht.2 he)

private theorem ratio_mono {u v k z : ℝ} (hu : 0 < u) (h : u ≤ v)
    (hk : 1 < u * k) (hz : 0 ≤ z) :
    v * z / ((v * k) ^ 2 - 1) ≤ u * z / ((u * k) ^ 2 - 1) := by
  have hk₀ : 0 < k := pos_of_mul_pos_right (zero_lt_one.trans hk) hu.le
  have hv := hu.trans_le h
  have hk' := hk.trans_le (mul_le_mul_of_nonneg_right h hk₀.le)
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have h₀ : 0 ≤ (v - u) * z * (v * u * k ^ 2 + 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hz) (by positivity)
  linarith only [h₀]

/-- For a single spectator of even selected degree we can retain the
numerator loss at D = 7. -/
theorem even_table : ∀ (b : Bool) (i t : Fin 4), i.val + 1 + t.val ≤ 4 →
    (i.val + 1) % 2 = 0 →
    let o := i.val + 1
    let m := (minRows b : ℚ) * 7 ^ t.val
    m * 48 ^ o / ((m * 7 ^ o) ^ 2 - 1) ≤ 203 / 250 * leg b ^ o * haar b o t.val := by
  decide +kernel

theorem seven_even (b : Bool) (E : Endpoint 7) (t : ℕ)
    (ho : 0 < E.selected) (hs : E.selected + t ≤ 4)
    (hb : minRows b * 7 ^ t ≤ E.bath) (he : E.selected % 2 = 0) :
    E.factor ≤ 203 / 250 * (leg b : ℝ) ^ E.selected * (haar b E.selected t : ℝ) := by
  have ht := even_table b ⟨E.selected - 1, by omega⟩ ⟨t, by omega⟩
    (by dsimp; omega) (by dsimp; omega)
  dsimp only at ht
  rw [Nat.sub_add_cancel ho] at ht
  have hm : (1 : ℝ) ≤ minRows b := by cases b <;> norm_num [minRows]
  have hu : (1 : ℝ) ≤ (minRows b : ℝ) * 7 ^ t :=
    one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num))
  have hk : (1 : ℝ) < (minRows b : ℝ) * 7 ^ t * 7 ^ E.selected :=
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 7) ho.ne').trans_le
      (le_mul_of_one_le_left (by positivity) hu)
  have h := ratio_mono (zero_lt_one.trans_le hu) (by exact_mod_cast hb : _ ≤ (E.bath : ℝ))
    hk (by positivity : (0 : ℝ) ≤ 48 ^ E.selected)
  rw [Endpoint.factor, Endpoint.Dim, show (7 ^ 2 - 1 : ℕ) = 48 by decide,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  refine h.trans ?_
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ht

/-- The parity correction is applied to the whole cut exactly once. -/
def parity (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 10 / 11

def credit (D k n : ℕ) : ℝ :=
  if k = 0 then 1 else if D = 7 ∧ n % 2 = 0 then 203 / 250 else 25 / 28

theorem parity_bounds (n : ℕ) : 10 / 11 ≤ parity n ∧ parity n ≤ 1 := by
  unfold parity
  split <;> norm_num

theorem credit_le (D k n : ℕ) (hk : k = 0 → n = 0) : credit D k n ≤ parity n := by
  unfold credit
  split
  · rename_i h
    norm_num [hk h, parity]
  refine le_trans ?_ (parity_bounds n).1
  split <;> norm_num

omit [NeZero D] in
theorem product_bound {α : Type*} (s : Finset α) (o : α → ℕ) (f w : α → ℝ)
    (hf : ∀ v ∈ s, 0 ≤ f v)
    (hw : ∀ v ∈ s, f v ≤ 25 / 28 * w v)
    (he : ∀ v ∈ s, D = 7 → o v % 2 = 0 → f v ≤ 203 / 250 * w v) :
    ∏ v ∈ s, f v ≤ credit D s.card (∑ v ∈ s, o v) * ∏ v ∈ s, w v := by
  by_cases h : s.card = 0
  · simp [Finset.card_eq_zero.mp h, credit]
  rw [credit, ite_eq_right h]
  by_cases h₁ : s.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h₁
    simp only [Finset.sum_singleton, Finset.prod_singleton]
    split
    · rename_i hv
      exact he v (by simp) hv.1 hv.2
    exact hw v (by simp)
  have h₂ : 2 ≤ s.card := by omega
  have hp := Finset.prod_le_prod₀ hf hw
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hp
  have hw₀ (v) (hv : v ∈ s) : 0 ≤ w v := by linarith [hf v hv, hw v hv]
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg hw₀))
  refine le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h₂) ?_
  split <;> norm_num

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (black : V → Bool)

def legs (s : Finset V) : ℕ := ∑ v ∈ s, (c.profile v).1

def weight (s : Finset V) : ℝ := ∏ v ∈ s, (leg (black v) : ℝ) ^ (c.profile v).1

def scale : ℝ := parity (legs c c.selectedEndpoints) * weight c black c.selectedEndpoints

theorem weight_pos (s : Finset V) : 0 < weight c black s := by
  exact Finset.prod_pos fun _ _ ↦ pow_pos (leg_pos _) _

theorem scale_pos : 0 < scale c black := by
  exact mul_pos (lt_of_lt_of_le (by norm_num) (parity_bounds _).1) (weight_pos _ _ _)

theorem white_le (h : ∀ v ∈ c.selectedEndpoints, black v = false) : scale c black ≤ 1 := by
  refine (mul_le_of_le_one_left (weight_pos _ _ _).le (parity_bounds _).2).trans ?_
  refine Finset.prod_le_one₀ (fun v _ ↦ (pow_pos (leg_pos _) _).le) fun v hv ↦ ?_
  rw [h v hv]
  exact pow_le_one₀ (leg_pos _).le (by norm_num [leg])

/-- A Haar sample may use any numbering of the surviving sites. Only the
number of bath rows and the selected degree enter this bound. -/
theorem family_bound (hD : 7 ≤ D) (hdeg : ∀ v, G.degree v ≤ 4)
    {α : Type*} [Fintype α] {s : Finset V} (hs : s ⊆ c.selectedEndpoints)
    (e : α ≃ s) (E : α → Endpoint D)
    (ho : ∀ i, (E i).selected = (c.profile (e i).val).1)
    (hb : ∀ i, minRows (black (e i).val) * D ^ (c.profile (e i).val).2 ≤ (E i).bath) :
    ∏ i, (E i).factor ≤ credit D s.card (legs c s) *
      (weight c black s * ∏ v ∈ s, (endpointHaar c black v : ℝ)) := by
  let w (v : V) := (leg (black v) : ℝ) ^ (c.profile v).1 * (endpointHaar c black v : ℝ)
  have h₁ (i) : 0 < (E i).selected := by
    rw [ho]
    exact c.selectedEndpoints_profile_pos _ (hs (e i).property)
  have h₂ (i) : (E i).selected + (c.profile (e i).val).2 ≤ 4 := by
    rw [ho]
    exact (Nat.le_add_right _ _).trans ((c.profile_fresh_sum _).le.trans (hdeg _))
  have hw (i) (_ : i ∈ Finset.univ) : (E i).factor ≤ 25 / 28 * w (e i).val := by
    have ht := (endpoint_bounds hD _ _ _ (h₁ i) (h₂ i) (hb i)).1
    rw [ho, mul_assoc] at ht
    exact ht
  have he (i) (_ : i ∈ Finset.univ) (hd : D = 7) (h : (c.profile (e i).val).1 % 2 = 0) :
      (E i).factor ≤ 203 / 250 * w (e i).val := by
    subst D
    rw [← ho] at h
    have ht := seven_even _ _ _ (h₁ i) (h₂ i) (hb i) h
    rw [ho, mul_assoc] at ht
    exact ht
  have ht := product_bound (D := D) Finset.univ (fun i ↦ (c.profile (e i).val).1)
    (fun i ↦ (E i).factor) (fun i ↦ w (e i).val) (fun _ _ ↦ Endpoint.factor_nonneg _) hw he
  rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_coe,
    e.sum_comp (fun v ↦ (c.profile v.val).1), Finset.sum_coe_sort s (fun v ↦ (c.profile v).1),
    e.prod_comp (fun v ↦ w v.val), Finset.prod_coe_sort s w] at ht
  unfold w at ht
  rw [Finset.prod_mul_distrib] at ht
  exact ht

open FrontierHaar (boundaryFactor)
open CheckerboardStar (spectators)

private abbrev Site (x : V) :=
  (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints

/-- The spectator product uses the actual measured set H, which can be
a proper subset of the black sites. -/
theorem spectator_bound (hD : 7 ≤ D) (hp : 3 ≤ p) (hdeg : ∀ v, G.degree v ≤ 4)
    (x : V) (H : Finset V) (hH : ∀ v ∈ H, black v = true) :
    boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p)) ≤
      credit D (spectators c x).card (legs c (spectators c x)) *
        (weight c black (spectators c x) * ∏ v ∈ spectators c x, (endpointHaar c black v : ℝ)) := by
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  have hs : S = spectators c x := checkerboardSpectatorCut_endpoints c x
  have sub : S ⊆ c.selectedEndpoints := by rw [hs]; exact Finset.erase_subset _ _
  have hn (v : S) : v.val ∉ (c.fullDeletion x).removed := by
    have hv : v.val ∈ c.selectedEndpoints.erase x := by
      change v.val ∈ spectators c x
      rw [← hs]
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
  let f := checkerboardMixedHaarEndpointAt c x H (by omega : 1 < D) (by omega : 2 ≤ p)
  rw [checkerboardMixedHaarList, boundaryFactor, Cut.haarListOfFn_eq,
    List.map_ofFn, List.prod_ofFn, ← hs]
  refine le_trans (le_of_eq ((Fintype.equivFin (Site c x)).symm.prod_comp (fun v ↦ (f v).factor)))
    (family_bound c black hD hdeg sub e f ?_ ?_)
  · intro i
    unfold f checkerboardMixedHaarEndpointAt
    split <;> rfl
  intro i
  change minRows (black i.val.val) * D ^ (c.profile i.val.val).2 ≤ _
  unfold f checkerboardMixedHaarEndpointAt
  split
  · rename_i hi
    rw [hH _ hi, minRows, ite_eq_left rfl, one_mul]
    exact le_rfl
  exact Nat.mul_le_mul_right _ (by unfold minRows; split <;> omega)

def startAt (hD : 7 ≤ D) (hp : 3 ≤ p) (v : c.AugmentedSite c.selectedEndpoints) :
    Endpoint D :=
  if black v.val.val then checkerboardSharpHaarEndpointAt c (by omega) v
  else c.cutHaarEndpointAt D p (by omega) v

theorem start_rows (hD : 7 ≤ D) (hp : 3 ≤ p) (v : c.AugmentedSite c.selectedEndpoints) :
    (startAt c black hD hp v).selected = (c.profile v.val.val).1 ∧
      minRows (black v.val.val) * D ^ (c.profile v.val.val).2 ≤ (startAt c black hD hp v).bath := by
  unfold startAt minRows
  split
  · rw [one_mul]
    exact ⟨rfl, le_rfl⟩
  exact ⟨rfl, Nat.mul_le_mul_right _ hp⟩

def startList (hD : 7 ≤ D) (hp : 3 ≤ p) : List (Endpoint D) :=
  Cut.haarListOfFn (startAt c black hD hp ∘ c.selectedSiteOrder)

theorem starting_bound (hD : 7 ≤ D) (hp : 3 ≤ p) (hdeg : ∀ v, G.degree v ≤ 4) :
    4 * boundaryFactor (startList c black hD hp) ≤ scale c black * startingHaarBound c black := by
  let s := c.selectedEndpoints
  let e : c.AugmentedSite s ≃ s := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun v := ⟨⟨v.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ v.property)⟩,
      v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := family_bound c black hD hdeg (Finset.Subset.refl s) e (startAt c black hD hp)
    (fun i ↦ (start_rows c black hD hp i).1) (fun i ↦ (start_rows c black hD hp i).2)
  have hk := credit_le D s.card (legs c s) (fun h ↦ by simp [legs, Finset.card_eq_zero.mp h])
  have ht : 0 ≤ ∏ v ∈ s, (endpointHaar c black v : ℝ) := by
    refine Finset.prod_nonneg fun v _ ↦ ?_
    exact_mod_cast CheckerboardStar.endpointHaar_nonneg c black v
  rw [startList, boundaryFactor, Cut.haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]
  rw [c.selectedSiteOrder.prod_comp (fun v ↦ (startAt c black hD hp v).factor)]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hk (mul_nonneg (weight_pos _ _ _).le ht)))
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  unfold scale startingHaarBound
  change 4 * (parity (legs c s) * (weight c black s * _)) =
    parity (legs c s) * weight c black s * (4 * ∏ v ∈ s, (endpointHaar c black v : ℝ))
  ring

theorem detached_bound (hD : 7 ≤ D) (hp : 3 ≤ p) (v : c.AugmentedSite c.selectedEndpoints)
    (hd : G.degree v.val.val = 4) (hf : c.freshNeighbors v.val.val = ∅) :
    let E := startAt c black hD hp v
    let b := black v.val.val
    let (o, t) := c.profile v.val.val
    E.factor * (1 - 1 / (E.Dim : ℝ)) ≤
      25 / 28 * (leg b : ℝ) ^ o * (detached b o t : ℝ) := by
  have hs := c.profile_fresh_sum v.val.val
  rw [hd, hf, Finset.card_empty, add_zero] at hs
  obtain ⟨ho, hb⟩ := start_rows c black hD hp v
  have hx := c.selectedEndpoints_profile_pos _ v.property
  rw [← ho] at hx hs
  have hh := (endpoint_bounds hD _ _ _ hx hs.le hb).2 hs
  rw [ho] at hh
  exact hh

end PEPSProofs.ReadoutBorn.CheckerboardScale
