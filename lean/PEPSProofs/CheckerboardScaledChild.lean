import PEPSProofs.CheckerboardScaledEndpoint

/-! Effect of one deletion on the scale. Fresh legs may end at old
spectators. We count the selected legs at those vertices additively. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)
open CheckerboardStar (spectators)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (black : V → Bool) (x : V)

theorem profile_zero (v : V) (h : v ∉ c.selectedEndpoints) : (c.profile v).1 = 0 := by
  by_contra hn
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn : 0 < (c.selectedAt v).card)
  exact h ((c.mem_selectedEndpoints v).mpr ⟨w, Cut.mem_selectedAt.mp hw⟩)

theorem scale_eq :
    scale c black = parity (∑ v, (c.profile v).1) *
      ∏ v, (leg (black v) : ℝ) ^ (c.profile v).1 := by
  unfold scale legs weight
  rw [Finset.sum_subset (Finset.subset_univ c.selectedEndpoints)
    (fun v _ hv ↦ profile_zero c v hv)]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) (fun v _ hv ↦ by rw [profile_zero c v hv, pow_zero])

theorem parent (hx : x ∈ c.selectedEndpoints) :
    scale c black = parity (legs c (spectators c x) + (c.profile x).1) *
      (weight c black (spectators c x) * (leg (black x) : ℝ) ^ (c.profile x).1) := by
  unfold scale weight legs
  change _ = parity ((∑ v ∈ c.selectedEndpoints.erase x, (c.profile v).1) + _) *
    ((∏ v ∈ c.selectedEndpoints.erase x, (leg (black v) : ℝ) ^ (c.profile v).1) * _)
  rw [Finset.sum_erase_add _ _ hx, Finset.prod_erase_mul _ _ hx]

def old (keep : Bool) : Finset V := if keep then spectators c x else ∅

theorem child_degree (hx : x ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x)
    (keep : Bool) (v : V) :
    ((c.child x J keep).profile v).1 =
      (if v ∈ old c x keep then (c.profile v).1 else 0) + if v ∈ J then 1 else 0 := by
  have hn : x ∉ c.selectedAt v := fun h ↦ hx (c.valid _ (Cut.mem_selectedAt.mp h)).2.2
  rw [c.child_eq_eraseRoot x J hJ, Cut.profile, c.selectedAt_eraseRoot]
  have he : (if keep = true ∧ v ≠ x then c.selectedAt v else ∅) =
      (if v ∈ old c x keep then c.selectedAt v else ∅) := by
    by_cases h : v ∈ c.selectedEndpoints
    · cases keep <;> simp [old, spectators, Cut.selectedEndpoints] at h ⊢
      simp [h]
    have hz : c.selectedAt v = ∅ := Finset.card_eq_zero.mp (profile_zero c v h)
    simp [hz]
  rw [he]
  dsimp only
  by_cases h : v ∈ old c x keep <;> by_cases hj : v ∈ J <;>
    simp [h, hj, Cut.profile, hn, Finset.union_comm]

theorem child (hx : x ∉ c.removed) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x)
    (keep : Bool) (hColor : ∀ v ∈ J, black v = !black x) :
    scale (c.child x J keep) black = parity (legs c (old c x keep) + J.card) *
      (weight c black (old c x keep) * (leg (!black x) : ℝ) ^ J.card) := by
  rw [scale_eq]
  simp_rw [child_degree c x hx J hJ keep]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem_eq, Finset.sum_ite_mem_eq]
  have ho (v : V) :
      (leg (black v) : ℝ) ^ (if v ∈ old c x keep then (c.profile v).1 else 0) =
        if v ∈ old c x keep then (leg (black v) : ℝ) ^ (c.profile v).1 else 1 := by
    split <;> simp
  have hn (v : V) :
      (leg (black v) : ℝ) ^ (if v ∈ J then 1 else 0 : ℕ) =
        if v ∈ J then (leg (!black x) : ℝ) else 1 := by
    split
    · rename_i hv
      rw [hColor v hv, pow_one]
    simp
  simp_rw [pow_add, ho, hn]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
  simp [legs, weight]

theorem parity_pos (n : ℕ) : 0 < parity n := by
  exact lt_of_lt_of_le (by norm_num) (parity_bounds n).1

theorem matrix_parity (n o t i : ℕ) (hs : o + t + i = 4) :
    parity (n + i) ≤ parity (n + o) * (loss t : ℝ) := by
  by_cases ht : t = 0
  · have he : (n + i) % 2 = (n + o) % 2 := by omega
    simp [parity, he, loss, ht]
  simp only [loss, ite_eq_right ht, Rat.cast_div, Rat.cast_ofNat]
  linarith only [(parity_bounds (n + i)).2, (parity_bounds (n + o)).1]

theorem credit_bounds (D k n : ℕ) (hk : k ≠ 0) :
    0 ≤ credit D k n ∧ credit D k n ≤ 25 / 28 := by
  rw [credit, ite_eq_right hk]
  split <;> norm_num

theorem scalar_parity (D k n o t i : ℕ) (hs : o + t + i = 4) (hk : k ≠ 0) :
    credit D k n * parity i ≤ parity (n + o) * (loss t : ℝ) * (discount D o t : ℝ) := by
  rw [discount]
  split
  · rename_i ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    have hi : i = 1 := by omega
    by_cases hn : n % 2 = 0
    · have h : (n + 3) % 2 ≠ 0 := by omega
      norm_num [credit, hk, parity, hi, h, hn, loss]
    have h : (n + 3) % 2 = 0 := by omega
    norm_num [credit, hk, parity, hi, h, hn, loss]
  · rw [Rat.cast_one, mul_one]
    have hc := (credit_bounds D k n hk).2
    have he : 1 ≤ (loss t : ℝ) := by unfold loss; split <;> norm_num
    refine (mul_le_of_le_one_right (credit_bounds D k n hk).1 (parity_bounds _).2).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (parity_pos _).le he)
    linarith only [hc, (parity_bounds (n + o)).1]

/-- The largest scaled coefficient occurs when all fresh legs are kept.
Even one omitted leg pays for a possible change in parity. -/
theorem coefficient {D : ℕ} (hD : 7 ≤ D) (n i j : ℕ) (hj : j ≤ i) (b : Bool) :
    (6 / (D : ℝ)) ^ (i - j) * (parity (n + j) * (leg b : ℝ) ^ j) ≤
      parity (n + i) * (leg b : ℝ) ^ i := by
  by_cases h : j = i
  · simp [h]
  have hp : 0 < i - j := by omega
  have hd : (7 : ℝ) ≤ D := by exact_mod_cast hD
  have ha : 0 ≤ 6 / (D : ℝ) := by positivity
  have hh : 6 / (D : ℝ) ≤ 10 / 11 * (leg b : ℝ) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd).trans ?_
    cases b <;> norm_num [leg]
  have hm := pow_le_pow_left₀ ha hh (i - j)
  rw [mul_pow] at hm
  have hr : (10 / 11 : ℝ) ^ (i - j) ≤ parity (n + i) := by
    refine le_trans ?_ (parity_bounds _).1
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 10 / 11)
      (by norm_num) (show 1 ≤ i - j by omega)
  have h₀ := leg_pos b
  refine (mul_le_mul hm
    (mul_le_of_le_one_left (pow_pos h₀ _).le (parity_bounds _).2)
    (mul_nonneg (parity_pos _).le (pow_pos h₀ _).le) (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  exact mul_le_mul_of_nonneg_right hr (pow_pos h₀ _).le

theorem ratio_pos (b : Bool) (o t i : ℕ) : 0 < (ratio b o t i : ℝ) := by
  have ht : 0 < (loss t : ℝ) := by unfold loss; split <;> norm_num
  have hb := leg_pos b
  have hn := leg_pos (!b)
  rw [ratio, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow]
  positivity

theorem ratio_cancel (b : Bool) (o t i : ℕ) :
    (leg b : ℝ) ^ o * (ratio b o t i : ℝ) = (loss t : ℝ) * (leg (!b) : ℝ) ^ i := by
  rw [ratio, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow]
  exact mul_div_cancel₀ _ (pow_pos (leg_pos b) _).ne'

theorem color (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    {J : Finset V} (hJ : J ⊆ c.freshNeighbors x) (v : V) (hv : v ∈ J) :
    black v = !black x := by
  have h := hColor ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hJ hv)).1)
  cases h₁ : black x <;> cases h₂ : black v <;> simp_all

theorem matrix_child {D : ℕ} (hD : 7 ≤ D) (hx : x ∈ c.selectedEndpoints)
    (hd : G.degree x = 4) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    let i := (c.freshNeighbors x).card
    (6 / (D : ℝ)) ^ (i - J.card) * scale (c.child x J true) black ≤
      scale c black * (ratio (black x) (c.profile x).1 (c.profile x).2 i : ℝ) := by
  intro i
  let n := legs c (spectators c x)
  have hp := matrix_parity n _ _ i ((c.profile_fresh_sum x).trans hd)
  have hw := weight_pos c black (spectators c x)
  have hc := (coefficient hD n i J.card (Finset.card_le_card hJ) (!black x)).trans
    (mul_le_mul_of_nonneg_right hp (pow_pos (leg_pos _) _).le)
  rw [child c black x (c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx))
    J hJ true (color c black x hColor hJ), parent c black x hx]
  simp only [old, ite_true]
  convert mul_le_mul_of_nonneg_left hc hw.le using 1
  · unfold n
    ring
  unfold n
  have hr := ratio_cancel (black x) (c.profile x).1 (c.profile x).2 i
  rw [mul_assoc, mul_assoc, hr]
  ring

/-- With a nonempty spectator set the scalar child discards all its
legs, so the Haar product must supply their missing weight. -/
theorem scalar_child {D : ℕ} (hD : 7 ≤ D) (hx : x ∈ c.selectedEndpoints)
    (hd : G.degree x = 4) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (hne : (spectators c x).Nonempty) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) :
    let i := (c.freshNeighbors x).card
    let S := spectators c x
    (6 / (D : ℝ)) ^ (i - J.card) * scale (c.child x J false) black *
        (credit D S.card (legs c S) * weight c black S) ≤
      scale c black * (ratio (black x) (c.profile x).1 (c.profile x).2 i : ℝ) *
        (discount D (c.profile x).1 (c.profile x).2 : ℝ) := by
  intro i S
  have hk : S.card ≠ 0 := (Finset.card_pos.mpr hne).ne'
  have hw := weight_pos c black S
  have hp := scalar_parity D S.card (legs c S) _ _ i ((c.profile_fresh_sum x).trans hd) hk
  have hc := coefficient hD 0 i J.card (Finset.card_le_card hJ) (!black x)
  simp only [zero_add] at hc
  rw [child c black x (c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx))
    J hJ false (color c black x hColor hJ), parent c black x hx]
  have he : old c x false = ∅ := rfl
  rw [he, show legs c ∅ = 0 by simp [legs], show weight c black ∅ = 1 by simp [weight],
    zero_add, one_mul]
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (credit_bounds D _ _ hk).1 hw.le)).trans ?_
  rw [mul_assoc (parity _) (weight _ _ _ * _) (↑(ratio _ _ _ _)),
    mul_assoc (weight _ _ _), ratio_cancel]
  convert mul_le_mul_of_nonneg_right hp
    (mul_nonneg hw.le (pow_pos (leg_pos (!black x)) i).le) using 1 <;> unfold S <;> ring

theorem detached_child (hx : x ∈ c.selectedEndpoints) (hf : c.freshNeighbors x = ∅) :
    25 / 28 * (leg (black x) : ℝ) ^ (c.profile x).1 * scale (c.fullDeletion x) black ≤
      scale c black := by
  have hr := c.root_not_removed x (c.selectedEndpoints_profile_pos _ hx)
  have he : c.fullDeletion x = c.child x ∅ true := by rw [Cut.fullDeletion, hf]
  rw [he, child c black x hr ∅ (Finset.empty_subset _) true (by simp), parent c black x hx]
  simp only [Finset.card_empty, add_zero, pow_zero, mul_one, old, ite_true]
  have h : 25 / 28 * parity (legs c (spectators c x)) ≤
      parity (legs c (spectators c x) + (c.profile x).1) := by
    linarith only [(parity_bounds (legs c (spectators c x))).2,
      (parity_bounds (legs c (spectators c x) + (c.profile x).1)).1]
  apply le_trans _ (mul_le_mul_of_nonneg_right h
    (mul_nonneg (weight_pos _ _ _).le (pow_pos (leg_pos _) _).le))
  exact le_of_eq (by ring)

open CheckerboardStar (Inputs inputDivisor endpointHaar)
open FrontierHaar (boundaryFactor)

/-- Apply the scale to a cut mean before using the six-dimensional recursion. -/
def normalized (F : Cut G → ℝ) (black : V → Bool) (c : Cut G) : ℝ :=
  F c / scale c black

def input (D : ℕ) (keep : Bool) (F : Cut G → ℝ) : ℝ :=
  ∑ J ∈ (c.freshNeighbors x).powerset,
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * F (c.child x J keep)

def normalizedInput (keep : Bool) (F : Cut G → ℝ) : ℝ :=
  ∑ J : Inputs c x, normalized F black (c.child x J.val keep) / (inputDivisor c x J : ℝ)

theorem input_nonneg (D : ℕ) (keep : Bool) (F : Cut G → ℝ) (hF : ∀ d, 0 ≤ F d) :
    0 ≤ input c x D keep F := by
  exact Finset.sum_nonneg fun J _ ↦ mul_nonneg (by positivity) (hF _)

theorem input_le (D : ℕ) (keep : Bool) (F : Cut G → ℝ) (hF : ∀ d, 0 ≤ F d)
    (a b : ℝ) (h : ∀ J : Finset V, J ⊆ c.freshNeighbors x →
      (6 / (D : ℝ)) ^ ((c.freshNeighbors x).card - J.card) *
        scale (c.child x J keep) black * a ≤ b) :
    a * input c x D keep F ≤ b * normalizedInput c black x keep F := by
  rw [input, ← Finset.sum_coe_sort, normalizedInput, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  have hj := Finset.mem_powerset.mp J.property
  let d := c.child x J.val keep
  let k := (c.freshNeighbors x).card - J.val.card
  have hs := scale_pos d black
  have hf : 0 ≤ normalized F black d / (6 : ℝ) ^ k :=
    div_nonneg (div_nonneg (hF d) hs.le) (by positivity)
  rw [Finset.card_sdiff_of_subset hj, inputDivisor, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h J.val hj) hf)
  change a * ((1 / (D : ℝ)) ^ k * F d) ≤
    (6 / (D : ℝ)) ^ k * scale d black * a * (F d / scale d black / 6 ^ k)
  rw [show (6 : ℝ) / D = 6 * (1 / D) by ring, mul_pow]
  exact le_of_eq (by field_simp)

theorem matrix_input {D : ℕ} (hD : 7 ≤ D) (hx : x ∈ c.selectedEndpoints)
    (hd : G.degree x = 4) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (F : Cut G → ℝ) (hF : ∀ d, 0 ≤ F d) :
    let r := ratio (black x) (c.profile x).1 (c.profile x).2 (c.freshNeighbors x).card
    input c x D true F ≤ scale c black * (r : ℝ) * normalizedInput c black x true F := by
  intro r
  simpa only [one_mul] using input_le c black x D true F hF 1 (scale c black * (r : ℝ))
    (fun J hJ ↦ by rw [mul_one]; exact matrix_child c black x hD hx hd hColor J hJ)

theorem scalar_input {D p : ℕ} [NeZero D] (hD : 7 ≤ D) (hp : 3 ≤ p)
    (hx : x ∈ c.selectedEndpoints) (hd : ∀ v, G.degree v = 4)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true) (hne : (spectators c x).Nonempty)
    (F : Cut G → ℝ) (hF : ∀ d, 0 ≤ F d) :
    let r := ratio (black x) (c.profile x).1 (c.profile x).2 (c.freshNeighbors x).card
    let δ := discount D (c.profile x).1 (c.profile x).2
    boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p)) *
      input c x D false F ≤ scale c black * (r : ℝ) * (δ : ℝ) *
        ((∏ v ∈ spectators c x, (endpointHaar c black v : ℝ)) * normalizedInput c black x false F) := by
  intro r δ
  let S := spectators c x
  let a := credit D S.card (legs c S) * weight c black S
  let b := scale c black * (r : ℝ) * (δ : ℝ)
  have hi := input_le c black x D false F hF a b
    (fun J hJ ↦ scalar_child c black x hD hx (hd x) hColor hne J hJ)
  have hh := spectator_bound c black hD hp (fun v ↦ (hd v).le) x H hH
  have hn : 0 ≤ ∏ v ∈ S, (endpointHaar c black v : ℝ) := by
    refine Finset.prod_nonneg fun v _ ↦ ?_
    exact_mod_cast CheckerboardStar.endpointHaar_nonneg c black v
  refine (mul_le_mul_of_nonneg_right hh (input_nonneg c x D false F hF)).trans ?_
  convert mul_le_mul_of_nonneg_left hi hn using 1
  · unfold a S
    ring
  unfold b S
  ring

end PEPSProofs.ReadoutBorn.CheckerboardScale
