import PEPSProofs.ReadoutWickRoot

/-! Reindex the exact sharp readout moments by ambient four-copy permutations. -/

open ManyBody (Edge)
open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [Fintype V] in
theorem wickPairMask_eq_empty {B S : Finset V} {v x : V} {m : Finset (Fin 2)}
    (hv : v ∈ S) (hx : x ∉ S) (hm : m ∈ wickPairMasks B S v x) : m = ∅ := by
  have hne : x ≠ v := fun h ↦ hx (h ▸ hv)
  simpa [wickPairMasks, hne, hx] using hm

omit [Fintype V] [LinearOrder V] in
theorem mem_wickJoinMasks_first {p t : ℕ} (m : V → Finset (Fin p)) (m' : V → Finset (Fin t))
    (x : V) (j : Fin p) : Fin.castAdd t j ∈ wickJoinMasks m m' x ↔ j ∈ m x := by
  simp only [wickJoinMasks, Finset.mem_filter, Finset.mem_univ, true_and, Fin.append_left, decide_eq_true_eq]

omit [Fintype V] [LinearOrder V] in
theorem mem_wickJoinMasks_second {p t : ℕ} (m : V → Finset (Fin p)) (m' : V → Finset (Fin t))
    (x : V) (j : Fin t) : Fin.natAdd p j ∈ wickJoinMasks m m' x ↔ j ∈ m' x := by
  simp only [wickJoinMasks, Finset.mem_filter, Finset.mem_univ, true_and, Fin.append_right, decide_eq_true_eq]

omit [Fintype V] [LinearOrder V] in
theorem wickJoinMasks_eq_empty {p t : ℕ} {m : V → Finset (Fin p)} {m' : V → Finset (Fin t)} {x : V}
    (hm : m x = ∅) (hm' : m' x = ∅) : wickJoinMasks m m' x = ∅ := by
  ext j
  refine @Fin.addCases p t (fun j ↦ j ∈ wickJoinMasks m m' x ↔ j ∈ (∅ : Finset (Fin (p + t)))) ?_ ?_ j
  · intro i
    simp [mem_wickJoinMasks_first, hm]
  · intro i
    rw [mem_wickJoinMasks_second, hm']
    simp

omit [Fintype V] [LinearOrder V] in
theorem wickJoinMasks_injective {p t : ℕ} {m n : V → Finset (Fin p)} {m' n' : V → Finset (Fin t)}
    (h : wickJoinMasks m m' = wickJoinMasks n n') : m = n ∧ m' = n' := by
  constructor
  · funext x
    ext j
    rw [← mem_wickJoinMasks_first m m', ← mem_wickJoinMasks_first n n', h]
  · funext x
    ext j
    rw [← mem_wickJoinMasks_second m m', ← mem_wickJoinMasks_second n n', h]

theorem support_ofSubtype_eq_mask {J : Type*} [Fintype J] [DecidableEq J] {T : Finset J} (π : Equiv.Perm T)
    (hπ : π.support = Finset.univ) : (Equiv.Perm.ofSubtype π).support = T := by
  ext j
  constructor
  · intro hj
    by_contra hn
    exact (Equiv.Perm.mem_support.mp hj) (Equiv.Perm.ofSubtype_apply_of_not_mem π hn)
  · intro hj
    have hj' : (⟨j, hj⟩ : T) ∈ π.support := by rw [hπ]; exact Finset.mem_univ _
    rw [Equiv.Perm.mem_support, Equiv.Perm.ofSubtype_apply_of_mem π hj]
    exact fun he ↦ (Equiv.Perm.mem_support.mp hj') (Subtype.ext he)

omit [Fintype V] [LinearOrder V] in
/-- Once each pair contributes a centered factor, every surviving permutation
moves an index in each pair. This gives the 21 states of the rooted spin bound. -/
theorem wickSpin_mem_states_of_masks (m m' : V → Finset (Fin 2)) (x : V)
    (hm : (m x).Nonempty) (hm' : (m' x).Nonempty) {σ : WickSpin}
    (hσ : σ.support = wickJoinMasks m m' x) : σ ∈ wickSpinStates := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hm'
  have h₀ : Fin.castAdd 2 i ∈ σ.support := hσ ▸ (mem_wickJoinMasks_first m m' x i).2 hi
  have h₁ : Fin.natAdd 2 j ∈ σ.support := hσ ▸ (mem_wickJoinMasks_second m m' x j).2 hj
  have hL : ¬ (σ 0 = 0 ∧ σ 1 = 1) := by
    intro h
    fin_cases i
    · exact (Equiv.Perm.mem_support.mp h₀) h.1
    · exact (Equiv.Perm.mem_support.mp h₀) h.2
  have hR : ¬ (σ 2 = 2 ∧ σ 3 = 3) := by
    intro h
    fin_cases j
    · exact (Equiv.Perm.mem_support.mp h₁) h.1
    · exact (Equiv.Perm.mem_support.mp h₁) h.2
  simp [wickSpinStates, wickSpinAllowed]
  tauto

private abbrev RootPairMasks (B S : Finset V) (r : V) := (x : V) → ↥(wickPairMasks B S r x)

private abbrev RootSpinIndex (B S : Finset V) (r : V) :=
  Σ m : RootPairMasks B S r, Σ m' : RootPairMasks B S r,
    (x : V) → Equiv.Perm (wickJoinMasks (fun u ↦ (m u).val) (fun u ↦ (m' u).val) x)

private def RootSpinIndex.Valid {B S : Finset V} {r : V} (i : RootSpinIndex B S r) : Prop :=
  ∀ x, (i.2.2 x).support = Finset.univ

private def RootSpinIndex.field {B S : Finset V} {r : V} (i : RootSpinIndex B S r) : V → WickSpin :=
  fun x ↦ Equiv.Perm.ofSubtype (i.2.2 x)

omit [Fintype V] in
/-- Full-support permutations determine both masks. This is why expanding the
two defects does not introduce an additional multiplicity per occupied site. -/
private theorem rootSpinIndex_field_injective (B S : Finset V) (r : V) :
    Function.Injective (fun i : {i : RootSpinIndex B S r // i.Valid} ↦ i.val.field) := by
  rintro ⟨⟨m, m', π⟩, hm⟩ ⟨⟨n, n', τ⟩, hn⟩ he
  have hs : wickJoinMasks (fun u ↦ (m u).val) (fun u ↦ (m' u).val) =
      wickJoinMasks (fun u ↦ (n u).val) (fun u ↦ (n' u).val) := by
    funext x
    exact (support_ofSubtype_eq_mask (π x) (hm x)).symm.trans
      ((congrArg Equiv.Perm.support (congrFun he x)).trans (support_ofSubtype_eq_mask (τ x) (hn x)))
  obtain ⟨h, h'⟩ := wickJoinMasks_injective hs
  have he₀ : m = n := funext fun x ↦ Subtype.ext (congrFun h x)
  have he₁ : m' = n' := funext fun x ↦ Subtype.ext (congrFun h' x)
  subst n
  subst n'
  have hp : π = τ := by
    funext x
    apply Equiv.ext
    intro j
    apply Subtype.ext
    have hj := congrArg (fun σ : WickSpin ↦ σ j.val) (congrFun he x)
    change (Equiv.Perm.ofSubtype (π x)) j.val = (Equiv.Perm.ofSubtype (τ x)) j.val at hj
    rw [Equiv.Perm.ofSubtype_apply_of_mem (π x) j.property,
      Equiv.Perm.ofSubtype_apply_of_mem (τ x) j.property] at hj
    exact hj
  subst τ
  rfl

/-- A field on the original graph has the identity spin off the occupied support. -/
def wickSupportFields (S : Finset V) : Finset (V → WickSpin) :=
  Finset.univ.filter fun σ ↦ (∀ x ∈ S, σ x ∈ wickSpinStates) ∧ (∀ x ∉ S, σ x = 1)

private theorem rootSpinIndex_field_mem {B S : Finset V} {r : V} (hr : r ∈ S)
    (i : {i : RootSpinIndex B S r // i.Valid}) : i.val.field ∈ wickSupportFields S := by
  let m (x : V) := (i.val.1 x).val
  let m' (x : V) := (i.val.2.1 x).val
  have hs (x : V) := support_ofSubtype_eq_mask (i.val.2.2 x) (i.property x)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro x hx
    exact wickSpin_mem_states_of_masks m m' x (wickPairMask_nonempty hx (i.val.1 x).property)
      (wickPairMask_nonempty hx (i.val.2.1 x).property) (hs x)
  · intro x hx
    have he := wickJoinMasks_eq_empty (m := m) (m' := m')
      (wickPairMask_eq_empty hr hx (i.val.1 x).property) (wickPairMask_eq_empty hr hx (i.val.2.1 x).property)
    apply Equiv.Perm.support_eq_empty_iff.mp
    exact (hs x).trans he

omit [Fintype V] in
theorem wickRootWeights_nonneg {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (r x : V) (a k j s : Fin 2) :
    0 ≤ wickRootWeights q h r a k x j s := by
  unfold wickRootWeights
  split_ifs
  · by_cases he : a = s <;> simp [flipWeight, he]
  · exact effectWeight_nonneg hq hq₁ h x s

omit [Fintype V] in
private theorem wickJoinWeights_nonneg {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (r x : V) (a k l : Fin 2) (j : Fin 4) (s : Fin 2) :
    0 ≤ wickJoinWeights (wickRootWeights q h r a k) (wickRootWeights q h r a l) x j s := by
  refine @Fin.addCases 2 2 (fun j ↦ 0 ≤ wickJoinWeights (wickRootWeights q h r a k)
    (wickRootWeights q h r a l) x j s) ?_ ?_ j
  · intro i
    simpa only [wickJoinWeights, Fin.append_left] using wickRootWeights_nonneg hq hq₁ h r x a k i s
  · intro i
    simpa only [wickJoinWeights, Fin.append_right] using wickRootWeights_nonneg hq hq₁ h r x a l i s

omit [Fintype V] in
private theorem wickJoinWeights_eq_effect_of_ne (q : ℝ) (h : V → Option (Fin 2)) {r x : V} (hx : x ≠ r)
    (a k l : Fin 2) : wickJoinWeights (wickRootWeights q h r a k) (wickRootWeights q h r a l) x =
      fun _ ↦ effectWeight q h x := by
  funext j
  refine @Fin.addCases 2 2 (fun j ↦ wickJoinWeights (wickRootWeights q h r a k)
    (wickRootWeights q h r a l) x j = effectWeight q h x) ?_ ?_ j
  · intro i
    simp [wickJoinWeights, wickRootWeights, hx]
  · intro i
    simp only [wickJoinWeights, Fin.append_right, wickRootWeights, hx, false_and, ite_false]

theorem wickReplicaCoefficient_ofReal_re {J : Type*} [Fintype J] [DecidableEq J] (w : J → Fin 2 → ℝ)
    (T : Finset J) (π : Equiv.Perm T) :
    ((wickReplicaCoefficient w T π).re : ℂ) = wickReplicaCoefficient w T π := by
  unfold wickReplicaCoefficient
  split_ifs <;> simp

private def RootSpinIndex.coeff {B S : Finset V} {r : V} (i : RootSpinIndex B S r)
    (q : ℝ) (h : V → Option (Fin 2)) (a k l : Fin 2) (x : V) : ℝ :=
  (wickReplicaCoefficient (wickJoinWeights (wickRootWeights q h r a k) (wickRootWeights q h r a l) x)
    (wickJoinMasks (fun u ↦ (i.1 u).val) (fun u ↦ (i.2.1 u).val) x) (i.2.2 x)).re

omit [Fintype V] in
private theorem RootSpinIndex.coeff_nonneg {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) {B S : Finset V} {r : V} (i : RootSpinIndex B S r) (a k l : Fin 2) (x : V) :
    0 ≤ i.coeff q h a k l x := by
  unfold coeff wickReplicaCoefficient
  split_ifs with hp
  · rw [Complex.ofReal_re]
    let T := wickJoinMasks (fun u ↦ (i.1 u).val) (fun u ↦ (i.2.1 u).val) x
    exact wickMixedPhysicalFactor_nonneg
      (fun (j : T) s ↦ wickJoinWeights_nonneg hq hq₁ h r x a k l j.val s) (i.2.2 x)
  · simp

omit [Fintype V] in
private theorem RootSpinIndex.coeff_le_one {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) {B S : Finset V} {r : V} (i : RootSpinIndex B S r) (a k l : Fin 2) (x : V) :
    i.coeff q h a k l x ≤ 1 := by
  unfold coeff wickReplicaCoefficient
  split_ifs with hp
  · rw [Complex.ofReal_re]
    let T := wickJoinMasks (fun u ↦ (i.1 u).val) (fun u ↦ (i.2.1 u).val) x
    exact wickMixedPhysicalFactor_le_one
      (fun (j : T) s ↦ wickJoinWeights_nonneg hq hq₁ h r x a k l j.val s)
      (fun (j : T) ↦ sum_wickJoinWeights (fun y t ↦ sum_wickRootWeights q h r y a k t)
        (fun y t ↦ sum_wickRootWeights q h r y a l t) x j.val) (i.2.2 x)
  · simp

omit [Fintype V] in
private theorem RootSpinIndex.coeff_le_purity {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) {B S : Finset V} {r : V} (i : RootSpinIndex B S r)
    (a k l : Fin 2) {x : V} (hx : x ∈ S.erase r) : i.coeff q h a k l x ≤ purity q := by
  have hx' := Finset.mem_erase.mp hx
  unfold coeff
  rw [wickJoinWeights_eq_effect_of_ne q h hx'.1 a k l]
  unfold wickReplicaCoefficient
  split_ifs with hp
  · rw [Complex.ofReal_re]
    have hm := wickPairMask_nonempty hx'.2 (i.1 x).property
    obtain ⟨j, hj⟩ := hm
    let T := wickJoinMasks (fun u ↦ (i.1 u).val) (fun u ↦ (i.2.1 u).val) x
    let elem : T := ⟨Fin.castAdd 2 j, (mem_wickJoinMasks_first _ _ _ j).2 hj⟩
    have hmove : i.2.2 x ≠ 1 := by
      intro hId
      have ht : elem ∈ (i.2.2 x).support := hp ▸ Finset.mem_univ elem
      simp [hId] at ht
    exact wickPhysicalFactor_le_readoutPurity q hq hq₁ h x hmove
  · simp only [Complex.zero_re]
    unfold purity
    positivity

private theorem RootSpinIndex.prod_coeff_le {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) {B S : Finset V} {r : V} (hr : r ∈ S)
    (i : RootSpinIndex B S r) (a k l : Fin 2) :
    (∏ x, i.coeff q h a k l x) ≤ purity q ^ (S.card - 1) := by
  classical
  calc
    _ ≤ ∏ x, if x ∈ S.erase r then purity q else 1 := by
      refine Finset.prod_le_prod₀ (s := Finset.univ) (f := i.coeff q h a k l)
        (g := fun x ↦ if x ∈ S.erase r then purity q else 1)
        (fun x _ ↦ i.coeff_nonneg hq hq₁ h a k l x) fun x _ ↦ ?_
      by_cases hx : x ∈ S.erase r
      · simpa only [ite_eq_left hx] using i.coeff_le_purity hq hq₁ h a k l hx
      · simpa only [ite_eq_right hx] using i.coeff_le_one hq hq₁ h a k l x
    _ = _ := by
      rw [← Finset.prod_filter]
      have hfilter : Finset.univ.filter (fun x ↦ x ∈ S.erase r) = S.erase r := by ext; simp
      rw [hfilter, Finset.prod_const, Finset.card_erase_of_mem hr]

/-- The product of the normalized weights on the actual graph edges. -/
def wickGraphSpinWeight {J : Type*} [Fintype J] [DecidableEq J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (σ : V → Equiv.Perm J) : ℝ :=
  ∏ e : Edge G, wickSpinEdgeWeight d (σ e.val.1) (σ e.val.2)

theorem wickGraphSpinWeight_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    {d : ℝ} (hd : 0 ≤ d) (σ : V → Equiv.Perm J) :
    0 ≤ wickGraphSpinWeight G d σ :=
  Finset.prod_nonneg fun _ _ ↦ wickSpinEdgeWeight_nonneg hd _ _

private def RootSpinIndex.contribution {B S : Finset V} {r : V} (i : RootSpinIndex B S r)
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (q : ℝ) (h : V → Option (Fin 2))
    (a k l : Fin 2) : ℝ :=
  (∏ x, i.coeff q h a k l x) * wickGraphSpinWeight G D i.field

private theorem RootSpinIndex.contribution_eq_zero {B S : Finset V} {r : V} (i : RootSpinIndex B S r)
    (q : ℝ) (h : V → Option (Fin 2)) (a k l : Fin 2) (hi : ¬ i.Valid) :
    i.contribution G D q h a k l = 0 := by
  classical
  obtain ⟨x, hx⟩ := not_forall.mp hi
  have hz : i.coeff q h a k l x = 0 := by
    unfold RootSpinIndex.coeff wickReplicaCoefficient
    rw [ite_eq_right hx, Complex.zero_re]
  unfold contribution
  rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, zero_mul]

set_option maxHeartbeats 1000000 in
private theorem wickRootOrientationMoment_re_eq_sum (hD : 0 < D) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a k l : Fin 2) :
    (wickRootOrientationMoment G D q h B S r a k l).re =
      ∑ i : RootSpinIndex B S r, i.contribution G D q h a k l := by
  classical
  unfold wickRootOrientationMoment
  simp_rw [wickPairSector_mul_integral hD _ _ (fun x j ↦ sum_wickRootWeights q h r x a k j)
    (fun x j ↦ sum_wickRootWeights q h r x a l j)]
  simp only [Fintype.sum_sigma, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  let i : RootSpinIndex B S r := ⟨m, m', π⟩
  let c (x : V) := wickReplicaCoefficient
    (wickJoinWeights (wickRootWeights q h r a k) (wickRootWeights q h r a l) x)
    (wickJoinMasks (fun u ↦ (m u).val) (fun u ↦ (m' u).val) x) (π x)
  have hc : (∏ x, c x) = ((∏ x, (c x).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun x _ ↦ (wickReplicaCoefficient_ofReal_re _ _ _).symm
  change ((∏ x, c x) * ∏ e : Edge G,
    (wickSpinEdgeWeight D (i.field e.val.1) (i.field e.val.2) : ℂ)).re = _
  rw [hc, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem wickRootOrientationMoment_re_nonneg (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (a k l : Fin 2) :
    0 ≤ (wickRootOrientationMoment G D q h B S r a k l).re := by
  rw [wickRootOrientationMoment_re_eq_sum hD]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Finset.prod_nonneg fun x _ ↦ i.coeff_nonneg hq hq₁ h a k l x)
    (wickGraphSpinWeight_nonneg (Nat.cast_nonneg D) i.field)

private theorem wickRootOrientationMoment_re_le_majorant (hD : 0 < D) (q : ℝ)
    (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (hr : r ∈ S) (a k l : Fin 2)
    (W : (V → WickSpin) → ℝ) (hW : ∀ σ, 0 ≤ W σ)
    (hb : ∀ i : RootSpinIndex B S r, i.Valid → (∏ x, i.coeff q h a k l x) ≤ W i.field) :
    (wickRootOrientationMoment G D q h B S r a k l).re ≤
      ∑ σ ∈ wickSupportFields S, W σ * wickGraphSpinWeight G D σ := by
  classical
  let I := {i : RootSpinIndex B S r // i.Valid}
  let f (i : I) := i.val.field
  calc
    _ = ∑ i : RootSpinIndex B S r, i.contribution G D q h a k l := wickRootOrientationMoment_re_eq_sum hD _ _ _ _ _ _ _ _
    _ = ∑ i : I, i.val.contribution G D q h a k l := by
      have hI : (Finset.univ : Finset I) = (Finset.univ : Finset (RootSpinIndex B S r)).subtype
          (fun i ↦ i.Valid) := by ext; simp
      rw [hI]
      rw [Finset.sum_subtype_eq_sum_filter (fun i : RootSpinIndex B S r ↦ i.contribution G D q h a k l)]
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
        i.contribution_eq_zero _ _ _ _ _ (fun hv ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    _ ≤ ∑ i : I, W (f i) * wickGraphSpinWeight G D (f i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hb i.val i.property) ?_
      exact wickGraphSpinWeight_nonneg (Nat.cast_nonneg D) (f i)
    _ = ∑ σ ∈ Finset.univ.image f, W σ * wickGraphSpinWeight G D σ := by
      symm
      exact Finset.sum_image (fun x _ y _ hxy ↦ rootSpinIndex_field_injective B S r hxy)
    _ ≤ ∑ σ ∈ wickSupportFields S, W σ * wickGraphSpinWeight G D σ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun σ _ _ ↦
        mul_nonneg (hW σ) (wickGraphSpinWeight_nonneg (Nat.cast_nonneg D) σ)
      intro σ hσ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hσ
      exact rootSpinIndex_field_mem hr i

/-- Every surviving Wick summand has a unique field. Each nonroot site pays a
single purity factor, even if it is active in both copies. -/
theorem wickRootOrientationMoment_re_le_fieldSum (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (hr : r ∈ S) (a k l : Fin 2) :
    (wickRootOrientationMoment G D q h B S r a k l).re ≤
      purity q ^ (S.card - 1) * ∑ σ ∈ wickSupportFields S, wickGraphSpinWeight G D σ := by
  rw [Finset.mul_sum]
  exact wickRootOrientationMoment_re_le_majorant hD q h B S r hr a k l
    (fun _ ↦ purity q ^ (S.card - 1)) (fun _ ↦ by unfold purity; positivity)
    (fun i _ ↦ i.prod_coeff_le hq hq₁ h hr a k l)

/-- Retain a permutation-dependent physical weight at every non-root site.
A measured site and the insertion may instead use the bound one. -/
theorem wickRootOrientationMoment_re_le_product (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (hr : r ∈ S) (a k l : Fin 2)
    (w : V → WickSpin → ℝ) (hw : ∀ x t, 0 ≤ w x t)
    (hlocal : ∀ x, (∀ t, 1 ≤ w x t) ∨ (x ≠ r ∧ ∀ (T : Finset (Fin 4)) (π : Equiv.Perm T),
      wickPhysicalFactor (effectWeight q h x) π ≤ w x (Equiv.Perm.ofSubtype π))) :
    (wickRootOrientationMoment G D q h B S r a k l).re ≤
      ∑ σ ∈ wickSupportFields S, (∏ x, w x (σ x)) * wickGraphSpinWeight G D σ := by
  refine wickRootOrientationMoment_re_le_majorant hD q h B S r hr a k l
    (fun σ ↦ ∏ x, w x (σ x)) (fun σ ↦ Finset.prod_nonneg fun x _ ↦ hw x _) ?_
  intro i hi
  refine Finset.prod_le_prod₀ (fun x _ ↦ i.coeff_nonneg hq hq₁ h a k l x) ?_
  intro x _
  rcases hlocal x with h₁ | ⟨hx, ht⟩
  · exact (i.coeff_le_one hq hq₁ h a k l x).trans (h₁ _)
  unfold RootSpinIndex.coeff
  rw [wickJoinWeights_eq_effect_of_ne q h hx a k l, wickReplicaCoefficient,
    ite_eq_left (hi x), Complex.ofReal_re]
  exact ht _ (i.2.2 x)

/-- The moment used in the native cavity bound is controlled by the positive
four-copy spin sum on the actual connected support. -/
theorem lintegral_deletionSharpActivity_sq_le_fieldSum (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (hr : r ∈ S) (a : Fin 2) :
    (∫⁻ x, deletionSharpActivity q h B S r a x ^ (2 : ℕ) ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal (2 * purity q ^ (S.card - 1) * ∑ σ ∈ wickSupportFields S, wickGraphSpinWeight G D σ) := by
  rw [lintegral_deletionSharpActivity_sq_eq_wick]
  apply ENNReal.ofReal_le_ofReal
  simp only [Complex.add_re, Complex.sub_re]
  have h00 := wickRootOrientationMoment_re_le_fieldSum (G := G) hD hq hq₁ h B S r hr a 0 0
  have h11 := wickRootOrientationMoment_re_le_fieldSum (G := G) hD hq hq₁ h B S r hr a 1 1
  have h01 := wickRootOrientationMoment_re_nonneg (G := G) hD hq hq₁ h B S r a 0 1
  have h10 := wickRootOrientationMoment_re_nonneg (G := G) hD hq hq₁ h B S r a 1 0
  rw [mul_assoc]
  linarith only [h00, h11, h01, h10]

end PEPSProofs.ReadoutBorn
