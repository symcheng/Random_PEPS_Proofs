import PEPSProofs.ReadoutWickEightPhysical
import PEPSProofs.ReadoutWickSupportBound

/-! The eight-copy support expansion, reindexed by actual permutation fields. -/

open ManyBody (Edge)
open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {D : ℕ}

abbrev WickEightSpin := Equiv.Perm (Fin 8)

/-- Replica slot in one of the four ordered pairs. -/
def wickEightReplicaIndex (pair : Fin 4) (copy : Fin 2) : Fin 8 :=
  ⟨2 * pair.val + copy.val, by omega⟩

/-- Each pair supplies at least one moved replica index. -/
def wickEightSpinStates : Finset WickEightSpin :=
  Finset.univ.filter fun σ ↦ ∀ i : Fin 4,
    wickEightReplicaIndex i 0 ∈ σ.support ∨ wickEightReplicaIndex i 1 ∈ σ.support

theorem wickEightSpinLength_two_le_of_mem {σ : WickEightSpin} (hσ : σ ∈ wickEightSpinStates) :
    2 ≤ wickSpinLength σ := by
  classical
  have h := (Finset.mem_filter.mp hσ).2
  let f (i : Fin 4) : σ.support := if h₀ : wickEightReplicaIndex i 0 ∈ σ.support then
    ⟨wickEightReplicaIndex i 0, h₀⟩ else ⟨wickEightReplicaIndex i 1, (h i).resolve_left h₀⟩
  have hval (i : Fin 4) : (f i).val.val / 2 = i.val := by
    unfold f
    split_ifs <;> (change (2 * i.val + _ : ℕ) / 2 = i.val) <;> omega
  have hinj : Function.Injective f := fun i j he ↦ Fin.ext ((hval i).symm.trans (he ▸ hval j))
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  have hc := twice_wickCycleCount_le_support σ
  unfold wickSpinLength
  omega

private abbrev EightPairMasks (B S : Finset V) (r : V) := Fin 4 → (x : V) → ↥(wickPairMasks B S r x)

private def eightMasks {B S : Finset V} {r : V} (m : EightPairMasks B S r) : V → Finset (Fin 8) :=
  wickEightMasks (fun x ↦ (m 0 x).val) (fun x ↦ (m 1 x).val) (fun x ↦ (m 2 x).val) (fun x ↦ (m 3 x).val)

omit [Fintype V] in
private theorem mem_eightMasks_iff {B S : Finset V} {r : V} (m : EightPairMasks B S r)
    (x : V) (i : Fin 4) (j : Fin 2) : wickEightReplicaIndex i j ∈ eightMasks m x ↔ j ∈ (m i x).val := by
  fin_cases i
  · change wickEightReplicaIndex 0 j ∈ eightMasks m x ↔ j ∈ (m 0 x).val
    have he : wickEightReplicaIndex 0 j = Fin.castAdd 4 (Fin.castAdd 2 j) := by
      apply Fin.ext
      simp [wickEightReplicaIndex]
    rw [he, eightMasks, wickEightMasks, mem_wickJoinMasks_first, mem_wickJoinMasks_first]
  · change wickEightReplicaIndex 1 j ∈ eightMasks m x ↔ j ∈ (m 1 x).val
    have he : wickEightReplicaIndex 1 j = Fin.castAdd 4 (Fin.natAdd 2 j) := by
      apply Fin.ext
      simp [wickEightReplicaIndex, Nat.add_comm]
    rw [he, eightMasks, wickEightMasks, mem_wickJoinMasks_first, mem_wickJoinMasks_second]
  · change wickEightReplicaIndex 2 j ∈ eightMasks m x ↔ j ∈ (m 2 x).val
    have he : wickEightReplicaIndex 2 j = Fin.natAdd 4 (Fin.castAdd 2 j) := by
      apply Fin.ext
      simp [wickEightReplicaIndex, Nat.add_comm]
    rw [he, eightMasks, wickEightMasks, mem_wickJoinMasks_second, mem_wickJoinMasks_first]
  · change wickEightReplicaIndex 3 j ∈ eightMasks m x ↔ j ∈ (m 3 x).val
    have he : wickEightReplicaIndex 3 j = Fin.natAdd 4 (Fin.natAdd 2 j) := by
      apply Fin.ext
      simp [wickEightReplicaIndex, Nat.add_assoc, Nat.add_comm]
    rw [he, eightMasks, wickEightMasks, mem_wickJoinMasks_second, mem_wickJoinMasks_second]

private abbrev EightSpinIndex (B S : Finset V) (r : V) :=
  Σ m : EightPairMasks B S r, (x : V) → Equiv.Perm (eightMasks m x)

private def EightSpinIndex.Valid {B S : Finset V} {r : V} (i : EightSpinIndex B S r) : Prop :=
  ∀ x, (i.2 x).support = Finset.univ

private def EightSpinIndex.field {B S : Finset V} {r : V} (i : EightSpinIndex B S r) : V → WickEightSpin :=
  fun x ↦ Equiv.Perm.ofSubtype (i.2 x)

omit [Fintype V] in
private theorem eightSpinIndex_field_injective (B S : Finset V) (r : V) :
    Function.Injective (fun i : {i : EightSpinIndex B S r // i.Valid} ↦ i.val.field) := by
  rintro ⟨⟨m, π⟩, hm⟩ ⟨⟨m', π'⟩, hm'⟩ h
  have he (x : V) : eightMasks m x = eightMasks m' x :=
    (support_ofSubtype_eq_mask (π x) (hm x)).symm.trans <|
      (congrArg Equiv.Perm.support (congrFun h x)).trans (support_ofSubtype_eq_mask (π' x) (hm' x))
  have hMask : m = m' := by
    funext k x
    apply Subtype.ext
    ext j
    rw [← mem_eightMasks_iff m, ← mem_eightMasks_iff m', he]
  subst m'
  have hPerm : π = π' := by
    funext x
    apply Equiv.ext
    intro j
    apply Subtype.ext
    have hj := congrArg (fun σ : WickEightSpin ↦ σ j.val) (congrFun h x)
    change (Equiv.Perm.ofSubtype (π x)) j.val = (Equiv.Perm.ofSubtype (π' x)) j.val at hj
    rw [Equiv.Perm.ofSubtype_apply_of_mem (π x) j.property,
      Equiv.Perm.ofSubtype_apply_of_mem (π' x) j.property] at hj
    exact hj
  subst π'
  rfl

/-- The off-support replicas are fixed, and on-support spins move a slot in every pair. -/
def wickEightSupportFields (S : Finset V) : Finset (V → WickEightSpin) :=
  Finset.univ.filter fun σ ↦ (∀ x ∈ S, σ x ∈ wickEightSpinStates) ∧ (∀ x ∉ S, σ x = 1)

private theorem eightSpinIndex_field_mem {B S : Finset V} {r : V} (hr : r ∈ S)
    (i : {i : EightSpinIndex B S r // i.Valid}) : i.val.field ∈ wickEightSupportFields S := by
  let m := i.val.1
  have hs (x : V) : (i.val.field x).support = eightMasks m x :=
    support_ofSubtype_eq_mask (i.val.2 x) (i.property x)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    obtain ⟨b, hb⟩ := wickPairMask_nonempty hx (m j x).property
    have hb' : wickEightReplicaIndex j b ∈ (i.val.field x).support := by
      rw [hs x, mem_eightMasks_iff]
      exact hb
    fin_cases b
    · exact Or.inl hb'
    · exact Or.inr hb'
  · intro x hx
    have em (j : Fin 4) := wickPairMask_eq_empty hr hx (m j x).property
    apply Equiv.Perm.support_eq_empty_iff.mp
    rw [hs x]
    exact wickJoinMasks_eq_empty (wickJoinMasks_eq_empty (em 0) (em 1))
      (wickJoinMasks_eq_empty (em 2) (em 3))

/-- Nonroot physical factors in the completely traced eight-copy spin sum. -/
def wickEightTracedWeight (S : Finset V) (r : V) (σ : V → WickEightSpin) : ℝ :=
  ∏ x ∈ S.erase r, (1 / 2 : ℝ) ^ wickSpinLength (σ x)

/-- Positive majorant of the near-half Wick sum, before the noise tilt. -/
def wickEightTracedFieldSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℝ) (S : Finset V) (r : V) : ℝ :=
  ∑ σ ∈ wickEightSupportFields S, wickEightTracedWeight S r σ * wickGraphSpinWeight G d σ

omit [Fintype V] in
private theorem wickEightTracedWeight_nonneg (S : Finset V) (r : V) (σ : V → WickEightSpin) :
    0 ≤ wickEightTracedWeight S r σ := Finset.prod_nonneg fun _ _ ↦ by positivity

private def EightSpinIndex.coeff {B S : Finset V} {r : V} (i : EightSpinIndex B S r)
    (q : ℝ) (h : V → Option (Fin 2)) (a k : Fin 2) (x : V) : ℝ :=
  (wickReplicaCoefficient (wickEightWeights (wickRootWeights q h r a k) x) (eightMasks i.1 x) (i.2 x)).re

private def EightSpinIndex.contribution {B S : Finset V} {r : V} (i : EightSpinIndex B S r)
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (q : ℝ) (h : V → Option (Fin 2)) (a k : Fin 2) : ℝ :=
  (∏ x, i.coeff q h a k x) * wickGraphSpinWeight G D i.field

private theorem EightSpinIndex.contribution_eq_zero {B S : Finset V} {r : V} (i : EightSpinIndex B S r)
    (q : ℝ) (h : V → Option (Fin 2)) (a k : Fin 2) (hi : ¬ i.Valid) :
    i.contribution G D q h a k = 0 := by
  classical
  obtain ⟨x, hx⟩ := not_forall.mp hi
  have hz : i.coeff q h a k x = 0 := by
    unfold coeff wickReplicaCoefficient
    rw [ite_eq_right hx, Complex.zero_re]
  unfold contribution
  rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, zero_mul]

set_option maxHeartbeats 1000000 in
private theorem wickRootFourth_re_eq_sum (hD : 0 < D) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a k : Fin 2) :
    (wickRootOrientationFourthMoment G D q h B S r a k).re =
      ∑ i : EightSpinIndex B S r, i.contribution G D q h a k := by
  classical
  rw [wickRootOrientationFourthMoment_eq_spinSum hD]
  simp only [Fintype.sum_sigma, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  let i : EightSpinIndex B S r := ⟨m, π⟩
  let c (x : V) := wickReplicaCoefficient (wickEightWeights (wickRootWeights q h r a k) x)
    (eightMasks m x) (π x)
  have hc : (∏ x, c x) = ((∏ x, (c x).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun x _ ↦ (wickReplicaCoefficient_ofReal_re _ _ _).symm
  change ((∏ x, c x) * ∏ e : Edge G,
    (wickSpinEdgeWeight D (i.field e.val.1) (i.field e.val.2) : ℂ)).re = _
  rw [hc, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- Reindex the exact eight-copy sum without counting any permutation more than
once, then extract the sitewise noise tilt. -/
theorem wickRootFourth_re_le_tracedFieldSum (hD : 0 < D) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (hr : r ∈ S) (a k : Fin 2) :
    (wickRootOrientationFourthMoment G D q h B S r a k).re ≤
      ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1) * wickEightTracedFieldSum G D S r := by
  classical
  let I := {i : EightSpinIndex B S r // i.Valid}
  let f (i : I) := i.val.field
  let C : ℝ := ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1)
  let W (σ : V → WickEightSpin) := wickEightTracedWeight S r σ * wickGraphSpinWeight G D σ
  have hC : 0 ≤ C := by unfold C; positivity
  have hW (σ : V → WickEightSpin) : 0 ≤ W σ := mul_nonneg (wickEightTracedWeight_nonneg S r σ)
    (wickGraphSpinWeight_nonneg (Nat.cast_nonneg D) σ)
  calc
    _ = ∑ i : EightSpinIndex B S r, i.contribution G D q h a k := wickRootFourth_re_eq_sum hD _ _ _ _ _ _ _
    _ = ∑ i : I, i.val.contribution G D q h a k := by
      have hI : (Finset.univ : Finset I) = (Finset.univ : Finset (EightSpinIndex B S r)).subtype
          (fun i ↦ i.Valid) := by ext; simp
      rw [hI, Finset.sum_subtype_eq_sum_filter (fun i : EightSpinIndex B S r ↦ i.contribution G D q h a k)]
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
        i.contribution_eq_zero _ _ _ _ (fun hv ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    _ ≤ ∑ i : I, C * W (f i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      unfold EightSpinIndex.contribution W
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (wickGraphSpinWeight_nonneg (Nat.cast_nonneg D) (f i))
      exact wickEightRootCoefficient_prod_le_traced hq hq₁ h S r hr a k _ i.val.2
    _ = ∑ σ ∈ Finset.univ.image f, C * W σ := by
      symm
      exact Finset.sum_image (fun x _ y _ hxy ↦ eightSpinIndex_field_injective B S r hxy)
    _ ≤ ∑ σ ∈ wickEightSupportFields S, C * W σ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun σ _ _ ↦ mul_nonneg hC (hW σ)
      intro σ hσ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hσ
      exact eightSpinIndex_field_mem hr i
    _ = _ := (Finset.mul_sum ..).symm

/-- The actual root fourth moment is controlled by one positive traced spin sum. -/
theorem lintegral_deletionSharpActivity_fourth_le_tracedFieldSum (hD : 0 < D) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (hr : r ∈ S) (a : Fin 2) :
    (∫⁻ x, deletionSharpActivity q h B S r a x ^ (4 : ℕ) ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal (16 * ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1) * wickEightTracedFieldSum G D S r) := by
  refine (lintegral_deletionSharpActivity_fourth_le_wick q h B S r a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h0 := wickRootFourth_re_le_tracedFieldSum (G := G) hD hq hq₁ h B S r hr a 0
  have h1 := wickRootFourth_re_le_tracedFieldSum (G := G) hD hq hq₁ h B S r hr a 1
  rw [mul_assoc]
  linarith only [h0, h1]

/-- The traced eight-copy weight remaining after paying `1/4` at an occupied site. -/
def wickEightExtractedWeight (σ : WickEightSpin) : ℝ := (1 / 2 : ℝ) ^ (wickSpinLength σ - 2)

theorem wickEightTracedWeight_eq_extracted (S : Finset V) (r : V) (hr : r ∈ S)
    {σ : V → WickEightSpin} (hσ : σ ∈ wickEightSupportFields S) :
    wickEightTracedWeight S r σ = (1 / 4 : ℝ) ^ (S.card - 1) * ∏ x ∈ S.erase r, wickEightExtractedWeight (σ x) := by
  have hσ' := (Finset.mem_filter.mp hσ).2.1
  unfold wickEightTracedWeight
  calc
    _ = ∏ x ∈ S.erase r, (1 / 4 : ℝ) * wickEightExtractedWeight (σ x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hl := wickEightSpinLength_two_le_of_mem (hσ' x (Finset.mem_erase.mp hx).2)
      have he : wickSpinLength (σ x) = 2 + (wickSpinLength (σ x) - 2) := by omega
      calc
        _ = (1 / 2 : ℝ) ^ (2 + (wickSpinLength (σ x) - 2)) := congrArg ((1 / 2 : ℝ) ^ ·) he
        _ = _ := by rw [pow_add]; norm_num [wickEightExtractedWeight]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hr]

/-- The interior sum after extracting both the traced site factor and every
boundary bond factor. -/
def wickEightPeeledSum (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℝ) (S : Finset V) (r : V) : ℝ :=
  ∑ σ ∈ wickEightSupportFields S,
    (∏ x ∈ S.erase r, wickEightExtractedWeight (σ x)) * wickInteriorWeight H d S σ

theorem wickEightTracedFieldSum_le_peeled (hHG : H ≤ G) {d : ℝ} (hd : 1 ≤ d)
    (S : Finset V) (r : V) (hr : r ∈ S) :
    wickEightTracedFieldSum G d S r ≤ (1 / 4 : ℝ) ^ (S.card - 1) * wickEightPeeledSum H d S r *
      d⁻¹ ^ (2 * supportBoundaryCount G S) := by
  unfold wickEightTracedFieldSum wickEightPeeledSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hσ).2
  have hbound := wickGraphSpinWeight_le_peeled_of_length hHG hd S 2
    (fun x hx ↦ wickEightSpinLength_two_le_of_mem (hin x hx)) hout
  rw [← pow_mul] at hbound
  calc
    _ ≤ wickEightTracedWeight S r σ * (wickInteriorWeight H d S σ * d⁻¹ ^ (2 * supportBoundaryCount G S)) :=
      mul_le_mul_of_nonneg_left hbound (wickEightTracedWeight_nonneg S r σ)
    _ = _ := by rw [wickEightTracedWeight_eq_extracted S r hr hσ]; ring

/-- The native fourth moment pays `D⁻²` on each real support boundary bond.
After the physical tilt, the remaining spin estimate is the peeled sum. -/
theorem lintegral_deletionSharpActivity_fourth_le_peeled (hD : 0 < D) (hHG : H ≤ G)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (hr : r ∈ S) (a : Fin 2) :
    (∫⁻ x, deletionSharpActivity q h B S r a x ^ (4 : ℕ) ∂gaussianGraphLaw G D 2) ≤
      ENNReal.ofReal (16 * (((1 + (1 - 2 * q)) ^ (8 : ℕ)) / 4) ^ (S.card - 1) *
        wickEightPeeledSum H D S r * (D : ℝ)⁻¹ ^ (2 * supportBoundaryCount G S)) := by
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  refine (lintegral_deletionSharpActivity_fourth_le_tracedFieldSum hD hq hq₁ h B S r hr a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (16 * ((1 + (1 - 2 * q)) ^ (8 : ℕ)) ^ (S.card - 1)) *
        ((1 / 4 : ℝ) ^ (S.card - 1) * wickEightPeeledSum H D S r *
          (D : ℝ)⁻¹ ^ (2 * supportBoundaryCount G S)) :=
      mul_le_mul_of_nonneg_left (wickEightTracedFieldSum_le_peeled hHG hd S r hr) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring

/-- The connected torus support supplies the actual sparse graph used in the
eight-copy moment and the one-predecessor budget for its peeling. -/
theorem torus_lintegral_deletionSharpActivity_fourth_le_peeled {L d : ℕ}
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hd : 0 < d)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : TorusVertex L L → Option (Fin 2))
    (B S : Finset (TorusVertex L L)) (r : TorusVertex L L) (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (a : Fin 2) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    ∃ (J : SimpleGraph (TorusVertex L L)) (dec : DecidableRel J.Adj) (k : ℕ),
      J ≤ Q ∧ @RootedPeeling _ _ J dec r S k ∧
      (2 * k + 4) * L ≤ supportBoundaryCount Q S * L + 4 * S.card ∧
      (∫⁻ x, deletionSharpActivity q h B S r a x ^ (4 : ℕ) ∂gaussianGraphLaw Q d 2) ≤
        ENNReal.ofReal (16 * (((1 + (1 - 2 * q)) ^ (8 : ℕ)) / 4) ^ (S.card - 1) *
          @wickEightPeeledSum _ _ _ J dec d S r * (d : ℝ)⁻¹ ^ (2 * supportBoundaryCount Q S)) := by
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  obtain ⟨J, dec, k, hJ, hp, hk⟩ := torus_rootedDeletionPeeling S ⟨r, hr⟩ hS
  let _ : DecidableRel J.Adj := dec
  exact ⟨J, dec, k, hJ, hp, hk, lintegral_deletionSharpActivity_fourth_le_peeled hd hJ hq hq₁ h B S r hr a⟩

end PEPSProofs.ReadoutBorn
