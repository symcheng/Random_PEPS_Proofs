import PEPSProofs.CheckerboardStarPlanarCheckedRow

/-! Exact rational deletion tariffs absorb the extra omitted input legs
when old deleted vertices are forgotten. This compares assigned child
prices and does not compare the normalized errors of two cuts. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open PEPSProofs.FrontierFive (Cut)
open scoped BigOperators

private theorem rationalTariff_drop : ∀ (black : Bool) (i c t : Fin 4),
    i.val + 1 + c.val ≤ 4 → t < c →
    let a := rationalTariff black (i.val + 1) c.val
    let b := rationalTariff black (i.val + 1) t.val
    let f := (6 : ℚ) ^ (c.val - t.val)
    a.weight ≤ b.weight ∧ a.haar ≤ b.haar ∧
      (if i.val + 1 + c.val < 4 then
        a.matrix * f ≤ b.matrix ∧ a.scalar * f ≤ b.scalar ∧
          a.cross * f ≤ b.cross ∧ a.signed * f ≤ b.signed
      else a.detached * f ≤ b.matrix ∧ a.detached * f ≤ b.signed) := by
  decide +kernel

private theorem rationalTariff_compare (black : Bool) (o c t : ℕ)
    (ho : 0 < o) (hc : o + c ≤ 4) (ht : t ≤ c) :
    let a := rationalTariff black o c
    let b := rationalTariff black o t
    let f := (6 : ℚ) ^ (c - t)
    a.weight ≤ b.weight ∧ a.haar ≤ b.haar ∧
      (o + c < 4 → a.matrix * f ≤ b.matrix ∧ a.scalar * f ≤ b.scalar ∧
        a.cross * f ≤ b.cross ∧ a.signed * f ≤ b.signed) ∧
      (o + c = 4 → t < c → a.detached * f ≤ b.matrix ∧ a.detached * f ≤ b.signed) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  let i : Fin 4 := ⟨o - 1, by omega⟩
  let j : Fin 4 := ⟨c, by omega⟩
  let k : Fin 4 := ⟨t, by omega⟩
  have hi : i.val + 1 = o := by dsimp [i]; omega
  have hSize : i.val + 1 + j.val ≤ 4 := by simpa only [hi, j] using hc
  have h := rationalTariff_drop black i j k hSize hlt
  rw [hi] at h
  change _ ∧ _ ∧ (if o + c < 4 then _ else _) at h
  refine ⟨h.1, h.2.1, fun hf ↦ ?_, fun hn _ ↦ ?_⟩
  · simpa only [ite_eq_left hf] using h.2.2
  · simpa only [ite_eq_right (by omega : ¬ o + c < 4)] using h.2.2

private theorem rationalTariff_nonnegs : ∀ (black : Bool) (i c : Fin 4),
    i.val + 1 + c.val ≤ 4 →
    let a := rationalTariff black (i.val + 1) c.val
    0 ≤ a.matrix ∧ 0 ≤ a.scalar ∧ 0 ≤ a.cross ∧ 0 ≤ a.signed ∧ 0 ≤ a.detached := by
  decide +kernel

private theorem rationalTariff_nonneg (black : Bool) {o c : ℕ} (ho : 0 < o) (hc : o + c ≤ 4) :
    let a := rationalTariff black o c
    0 ≤ a.matrix ∧ 0 ≤ a.scalar ∧ 0 ≤ a.cross ∧ 0 ≤ a.signed ∧ 0 ≤ a.detached := by
  let i : Fin 4 := ⟨o - 1, by omega⟩
  let j : Fin 4 := ⟨c, by omega⟩
  have hi : i.val + 1 = o := by dsimp [i]; omega
  have hSize : i.val + 1 + j.val ≤ 4 := by simpa only [hi, j] using hc
  simpa only [hi, j] using rationalTariff_nonnegs black i j hSize

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {original relaxed : Cut G}

private theorem exactProfile_selected_eq (h : original.Relaxation relaxed) (x : V) :
    (relaxed.profile x).1 = (original.profile x).1 :=
  congrArg Finset.card (h.selectedAt_eq x)

private theorem traceProfile_bound (hDegree : ∀ v, G.degree v ≤ 4) (c : Cut G) (x : V) :
    (c.profile x).1 + (c.profile x).2 ≤ 4 := by
  have h := c.profile_fresh_sum x
  have hg := hDegree x
  omega

/-- The exact general stop on the original cut is bounded by the
relaxed cut's general stop. Their selected oriented edges are equal. -/
theorem generalStopPrice_le_of_relaxation (h : original.Relaxation relaxed)
    (hDegree : ∀ v, G.degree v ≤ 4) (black : V → Bool) :
    generalStopPrice original black ≤ generalStopPrice relaxed black := by
  unfold generalStopPrice Cut.blackSelected cutWeightPrices
  rw [h.selected_eq]
  split
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _ (fun x _ ↦ ?_) (fun x _ ↦ ?_)) ?_
    · unfold weight
      split <;> positivity
    · rw [exactProfile_selected_eq h]
      by_cases ho : (original.profile x).1 = 0
      · simp [ho, weight]
      · exact (rationalTariff_compare (black x) _ _ _ (Nat.pos_of_ne_zero ho)
          (traceProfile_bound hDegree original x) (h.traced_le x)).1
    · unfold mixedFactor
      positivity

private theorem exactSpectatorProduct_le (h : original.Relaxation relaxed)
    (hDegree : ∀ v, G.degree v ≤ 4) (black : V → Bool) (x : V) :
    (∏ y ∈ spectators original x, (endpointHaar original black y : ℝ)) ≤
      ∏ y ∈ spectators relaxed x, (endpointHaar relaxed black y : ℝ) := by
  have hSpectators : spectators relaxed x = spectators original x := by
    simp only [spectators, h.selected_eq]
  rw [hSpectators]
  refine Finset.prod_le_prod₀ (fun y _ ↦ ?_) (fun y _ ↦ ?_)
  · exact_mod_cast endpointHaar_nonneg original black y
  · unfold endpointHaar
    rw [exactProfile_selected_eq h]
    by_cases ho : (original.profile y).1 = 0
    · simp [ho, haar]
    · exact_mod_cast (rationalTariff_compare (black y) _ _ _ (Nat.pos_of_ne_zero ho)
        (traceProfile_bound hDegree original y) (h.traced_le y)).2.1

private theorem scaledPrice_le {a b x y f : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hx : x ≤ f * y) (hab : a * f ≤ b) : a * x ≤ b * y :=
  (mul_le_mul_of_nonneg_left hx ha).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hab hy)

/-- The actual root has a valid deletion kind whose discounted charge
is at most the charge in the relaxed cut. Omitted actual child subsets
only contribute nonnegative terms to the relaxed sum. -/
theorem discountedDeletionCharge_le_of_relaxation (h : original.Relaxation relaxed)
    (hDegree : ∀ v, G.degree v ≤ 4) (black : V → Bool) (x : V)
    (hxDegree : G.degree x = 4) (ho : 0 < (original.profile x).1)
    (kind : PlanarDeletionKind)
    (hKind : match kind with
      | .detached => relaxed.freshNeighbors x = ∅
      | .signed => (relaxed.freshNeighbors x).Nonempty ∧ spectators relaxed x = ∅
      | .mixed => (relaxed.freshNeighbors x).Nonempty)
    (v u : Inputs original x → ℝ) (vr ur : Inputs relaxed x → ℝ)
    (hU : ∀ J, 0 ≤ u J) (hVr : ∀ J, 0 ≤ vr J) (hUr : ∀ J, 0 ≤ ur J)
    (hVle : ∀ J, v J ≤ vr (inputEmbedding h x J))
    (hUle : ∀ J, u J ≤ ur (inputEmbedding h x J)) :
    ∃ actualKind : PlanarDeletionKind,
      (match actualKind with
       | .detached => original.freshNeighbors x = ∅
       | .signed => (original.freshNeighbors x).Nonempty ∧ spectators original x = ∅
       | .mixed => (original.freshNeighbors x).Nonempty) ∧
      discountedDeletionCharge original black x actualKind v u ≤
        discountedDeletionCharge relaxed black x kind vr ur := by
  let o := (original.profile x).1
  let c := (original.profile x).2
  let t := (relaxed.profile x).2
  let b := black x
  let f := (6 : ℝ) ^ (c - t)
  let X := ∑ J, v J / (inputDivisor original x J : ℝ)
  let Xr := ∑ J, vr J / (inputDivisor relaxed x J : ℝ)
  let U := ∑ J, u J / (inputDivisor original x J : ℝ)
  let Ur := ∑ J, ur J / (inputDivisor relaxed x J : ℝ)
  let H := ∏ y ∈ spectators original x, (endpointHaar original black y : ℝ)
  let Hr := ∏ y ∈ spectators relaxed x, (endpointHaar relaxed black y : ℝ)
  let Y := H * U
  let Yr := Hr * Ur
  have hProfile := exactProfile_selected_eq h x
  have hC : o + c + (original.freshNeighbors x).card = 4 :=
    (original.profile_fresh_sum x).trans hxDegree
  have hT : o + t + (relaxed.freshNeighbors x).card = 4 := by
    have ht := (relaxed.profile_fresh_sum x).trans hxDegree
    rwa [hProfile] at ht
  have ht : t ≤ c := h.traced_le x
  have hCompare := rationalTariff_compare b o c t ho (by omega) ht
  have ha := rationalTariff_nonneg b (o := o) (c := c) ho (by omega)
  have hb := rationalTariff_nonneg b (o := o) (c := t) ho (by omega)
  have hU₀ : 0 ≤ U := Finset.sum_nonneg fun J _ ↦ div_nonneg (hU J) (Nat.cast_nonneg _)
  have hUr₀ : 0 ≤ Ur := Finset.sum_nonneg fun J _ ↦ div_nonneg (hUr J) (Nat.cast_nonneg _)
  have hXr₀ : 0 ≤ Xr := Finset.sum_nonneg fun J _ ↦ div_nonneg (hVr J) (Nat.cast_nonneg _)
  have hH₀ : 0 ≤ H := Finset.prod_nonneg fun y _ ↦ by exact_mod_cast endpointHaar_nonneg original black y
  have hHr₀ : 0 ≤ Hr := Finset.prod_nonneg fun y _ ↦ by exact_mod_cast endpointHaar_nonneg relaxed black y
  have hY₀ : 0 ≤ Y := mul_nonneg hH₀ hU₀
  have hYr₀ : 0 ≤ Yr := mul_nonneg hHr₀ hUr₀
  have hf : 0 ≤ f := by dsimp only [f]; positivity
  have hX : X ≤ f * Xr := childSum_le_scaled_relaxation h x v vr hVr hVle
  have hY : Y ≤ f * Yr := by
    have hH : H ≤ Hr := exactSpectatorProduct_le h hDegree black x
    have hU' : U ≤ f * Ur := childSum_le_scaled_relaxation h x u ur hUr hUle
    calc
      Y ≤ Hr * U := mul_le_mul_of_nonneg_right hH hU₀
      _ ≤ Hr * (f * Ur) := mul_le_mul_of_nonneg_left hU' hHr₀
      _ = f * Yr := by dsimp only [Yr]; ring
  have hSpectators : spectators relaxed x = spectators original x := by
    simp only [spectators, h.selected_eq]
  have hRate : 0 ≤ ((99999 : ℝ) / 100000) := by norm_num
  have castScale {a b : ℚ} (hab : a * (6 : ℚ) ^ (c - t) ≤ b) : (a : ℝ) * f ≤ (b : ℝ) := by
    dsimp only [f]
    exact_mod_cast hab
  by_cases hEmpty : original.freshNeighbors x = ∅
  · let empty₀ : Inputs original x := ⟨∅, Finset.empty_mem_powerset _⟩
    let empty₁ : Inputs relaxed x := ⟨∅, Finset.empty_mem_powerset _⟩
    have hEmptyMap : inputEmbedding h x empty₀ = empty₁ := Subtype.ext rfl
    have hXEmpty : X = v empty₀ := by
      dsimp only [X]
      rw [Finset.sum_eq_single empty₀]
      · simp [inputDivisor, hEmpty]
      · intro J _ hNe
        have hJ : J.val ⊆ original.freshNeighbors x := Finset.mem_powerset.mp J.prop
        exact (hNe (Subtype.ext (Finset.subset_empty.mp (hJ.trans (le_of_eq hEmpty))))).elim
      · simp
    have hFull : o + c = 4 := by simpa only [hEmpty, Finset.card_empty, Nat.add_zero] using hC
    refine ⟨.detached, hEmpty, ?_⟩
    cases kind with
    | detached =>
      have htFull : o + t = 4 := by simpa only [hKind, Finset.card_empty, Nat.add_zero] using hT
      have hEq : t = c := by omega
      have hValue : v empty₀ ≤ vr empty₁ := by simpa only [hEmptyMap] using hVle empty₀
      have hCoeff : 0 ≤ (detached b o c : ℝ) := by exact_mod_cast ha.2.2.2.2
      unfold discountedDeletionCharge
      rw [hProfile]
      apply div_le_div_of_nonneg_right _ hRate
      change (detached b o c : ℝ) * v empty₀ ≤ (detached b o t : ℝ) * vr empty₁
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hValue hCoeff
    | signed =>
      have hCard := Finset.card_pos.mpr hKind.1
      have hCoeff : (detached b o c : ℝ) * f ≤ (signedPrice b o t : ℝ) := by
        exact castScale (hCompare.2.2.2 hFull (by omega)).2
      have hNonneg : 0 ≤ (detached b o c : ℝ) := by exact_mod_cast ha.2.2.2.2
      unfold discountedDeletionCharge
      rw [hProfile]
      exact div_le_div_of_nonneg_right
        (scaledPrice_le hNonneg hXr₀ (hXEmpty ▸ hX) hCoeff) hRate
    | mixed =>
      have hCard := Finset.card_pos.mpr hKind
      have hCoeff : (detached b o c : ℝ) * f ≤ (matrixPrice b o t : ℝ) := by
        exact castScale (hCompare.2.2.2 hFull (by omega)).1
      have hNonneg : 0 ≤ (detached b o c : ℝ) := by exact_mod_cast ha.2.2.2.2
      have hScalar : 0 ≤ (scalarPrice b o t : ℝ) := by exact_mod_cast hb.2.1
      have hCross : 0 ≤ (crossPrice b o t : ℝ) := by exact_mod_cast hb.2.2.1
      unfold discountedDeletionCharge
      rw [hProfile]
      exact div_le_div_of_nonneg_right
        ((scaledPrice_le hNonneg hXr₀ (hXEmpty ▸ hX) hCoeff).trans
          (le_add_of_nonneg_right (mul_nonneg hScalar hYr₀) |>.trans
            (le_add_of_nonneg_right (mul_nonneg hCross (Real.sqrt_nonneg _))))) hRate
  · have hFresh : (original.freshNeighbors x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hCard := Finset.card_pos.mpr hFresh
    have hTariffs := hCompare.2.2.1 (by omega : o + c < 4)
    cases kind with
    | detached =>
      exact (hEmpty (Finset.subset_empty.mp ((h.freshNeighbors_subset x).trans (le_of_eq hKind)))).elim
    | signed =>
      refine ⟨.signed, ⟨hFresh, hSpectators ▸ hKind.2⟩, ?_⟩
      have hCoeff : (signedPrice b o c : ℝ) * f ≤ (signedPrice b o t : ℝ) := castScale hTariffs.2.2.2
      have hNonneg : 0 ≤ (signedPrice b o c : ℝ) := by exact_mod_cast ha.2.2.2.1
      unfold discountedDeletionCharge
      rw [hProfile]
      exact div_le_div_of_nonneg_right (scaledPrice_le hNonneg hXr₀ hX hCoeff) hRate
    | mixed =>
      refine ⟨.mixed, hFresh, ?_⟩
      have hA : 0 ≤ (matrixPrice b o c : ℝ) := by exact_mod_cast ha.1
      have hB : 0 ≤ (scalarPrice b o c : ℝ) := by exact_mod_cast ha.2.1
      have hG : 0 ≤ (crossPrice b o c : ℝ) := by exact_mod_cast ha.2.2.1
      have hACoeff : (matrixPrice b o c : ℝ) * f ≤ (matrixPrice b o t : ℝ) := castScale hTariffs.1
      have hBCoeff : (scalarPrice b o c : ℝ) * f ≤ (scalarPrice b o t : ℝ) := castScale hTariffs.2.1
      have hGCoeff : (crossPrice b o c : ℝ) * f ≤ (crossPrice b o t : ℝ) := castScale hTariffs.2.2.1
      have hSquareRoot : Real.sqrt (X * Y) ≤ f * Real.sqrt (Xr * Yr) := by
        calc
          _ ≤ Real.sqrt ((f * Xr) * (f * Yr)) :=
            Real.sqrt_le_sqrt (mul_le_mul hX hY hY₀ (mul_nonneg hf hXr₀))
          _ = _ := by
            rw [show (f * Xr) * (f * Yr) = (f * f) * (Xr * Yr) by ring,
              Real.sqrt_mul (mul_nonneg hf hf), Real.sqrt_mul_self hf]
      unfold discountedDeletionCharge
      rw [hProfile]
      exact div_le_div_of_nonneg_right (add_le_add
        (add_le_add (scaledPrice_le hA hXr₀ hX hACoeff) (scaledPrice_le hB hYr₀ hY hBCoeff))
        (scaledPrice_le hG (Real.sqrt_nonneg _) hSquareRoot hGCoeff)) hRate

/-- The exact discounted tariff is nonnegative for nonnegative values of
the two children at a selected root of degree at most four. -/
theorem discountedDeletionCharge_nonneg (c : Cut G) (black : V → Bool) (x : V)
    (kind : PlanarDeletionKind) (v u : Inputs c x → ℝ)
    (hSelected : ∃ y, (x, y) ∈ c.selected) (hDegree : G.degree x ≤ 4)
    (hv : ∀ K, 0 ≤ v K) (hu : ∀ K, 0 ≤ u K) :
    0 ≤ discountedDeletionCharge c black x kind v u := by
  obtain ⟨y, hy⟩ := hSelected
  have ho : 0 < (c.profile x).1 := Finset.card_pos.mpr ⟨y, Cut.mem_selectedAt.mpr hy⟩
  have hp := c.profile_fresh_sum x
  have hProfile : (c.profile x).1 + (c.profile x).2 ≤ 4 := by omega
  obtain ⟨ha, hb, hg, hs, hd⟩ := rationalTariff_nonneg (black x) ho hProfile
  have hMatrix : 0 ≤ ∑ K, v K / (inputDivisor c x K : ℝ) :=
    Finset.sum_nonneg fun K _ ↦ div_nonneg (hv K) (Nat.cast_nonneg _)
  have hScalar : 0 ≤ ∑ K, u K / (inputDivisor c x K : ℝ) :=
    Finset.sum_nonneg fun K _ ↦ div_nonneg (hu K) (Nat.cast_nonneg _)
  have hHaar : 0 ≤ ∏ w ∈ spectators c x, (endpointHaar c black w : ℝ) :=
    Finset.prod_nonneg fun w _ ↦ by exact_mod_cast endpointHaar_nonneg c black w
  have hRate : (0 : ℝ) ≤ 99999 / 100000 := by norm_num
  cases kind
  · exact div_nonneg (mul_nonneg (by exact_mod_cast hd) (hv _)) hRate
  · exact div_nonneg (mul_nonneg (by exact_mod_cast hs) hMatrix) hRate
  · exact div_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (by exact_mod_cast ha) hMatrix)
        (mul_nonneg (by exact_mod_cast hb) (mul_nonneg hHaar hScalar)))
      (mul_nonneg (by exact_mod_cast hg) (Real.sqrt_nonneg _))) hRate

end PEPSProofs.ReadoutBorn.CheckerboardStar
