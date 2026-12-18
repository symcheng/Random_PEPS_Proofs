import PEPSProofs.CheckerboardStarStep

/-! Compare continuations after forgetting old deletions while keeping
every selected cut edge. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The second cut forgets part of the first cut's deleted set while
retaining the selected oriented edges. -/
structure Relaxation (original relaxed : Cut G) : Prop where
  removed_subset : relaxed.removed ⊆ original.removed
  selected_eq : relaxed.selected = original.selected

namespace Relaxation

variable {original relaxed : Cut G} (h : Relaxation original relaxed)

include h

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedAt_eq (x : V) : relaxed.selectedAt x = original.selectedAt x := by
  simp only [selectedAt, h.selected_eq]

theorem freshNeighbors_subset (x : V) :
    original.freshNeighbors x ⊆ relaxed.freshNeighbors x := by
  intro y hy
  obtain ⟨hAdj, hLive⟩ := Finset.mem_sdiff.mp hy
  exact Finset.mem_sdiff.mpr ⟨hAdj, fun hDel ↦ hLive (h.removed_subset hDel)⟩

theorem traced_le (x : V) : (relaxed.profile x).2 ≤ (original.profile x).2 := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hOld, hNotSelected⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hAdj, hDel⟩ := Finset.mem_inter.mp hOld
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hAdj, h.removed_subset hDel⟩, ?_⟩
  intro hSel
  apply hNotSelected
  rwa [h.selectedAt_eq x]

/-- The old child subsets are still legal after relaxation. The new
inputs increase each of their weight exponents by the lost trace count. -/
theorem dropExponent_eq (x : V) (J : Finset V) (hJ : J ⊆ original.freshNeighbors x) :
    (relaxed.freshNeighbors x).card - J.card =
      ((original.profile x).2 - (relaxed.profile x).2) +
        ((original.freshNeighbors x).card - J.card) := by
  have h₁ := original.profile_fresh_sum x
  have h₂ := relaxed.profile_fresh_sum x
  change (relaxed.selectedAt x).card + (relaxed.profile x).2 +
    (relaxed.freshNeighbors x).card = G.degree x at h₂
  change (original.selectedAt x).card + (original.profile x).2 +
    (original.freshNeighbors x).card = G.degree x at h₁
  rw [h.selectedAt_eq x] at h₂
  have hCard := Finset.card_le_card hJ
  have hTraced := h.traced_le x
  omega

/-- Matching the same subset of old inputs commutes with forgetting old
deletions, whether or not the old spectators are retained. -/
theorem eraseRoot (x : V) (J : Finset V) (hJ : J ⊆ original.freshNeighbors x) (keep : Bool) :
    Relaxation (original.eraseRoot x J hJ keep)
      (relaxed.eraseRoot x J (hJ.trans (h.freshNeighbors_subset x)) keep) := by
  constructor
  · exact Finset.insert_subset_insert _ h.removed_subset
  · simp only [Cut.eraseRoot, h.selected_eq]

end Relaxation

end PEPSProofs.FrontierFive.Cut

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {original relaxed : Cut G}

/-- View a subset of original inputs as a subset of relaxed inputs. -/
def inputEmbedding (h : original.Relaxation relaxed) (x : V) :
    Inputs original x ↪ Inputs relaxed x where
  toFun J := ⟨J.val, Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp J.property).trans (h.freshNeighbors_subset x))⟩
  inj' := fun _ _ hEq ↦ Subtype.ext (congrArg (fun J : Inputs relaxed x ↦ J.val) hEq)

/-- In a matched child sum, the discarded branches have nonnegative
charge and the retained weights differ by exactly (6^e). -/
theorem childSum_le_scaled_relaxation (h : original.Relaxation relaxed) (x : V)
    (p : Inputs original x → ℝ) (q : Inputs relaxed x → ℝ)
    (hQ : ∀ J, 0 ≤ q J) (hCompare : ∀ J, p J ≤ q (inputEmbedding h x J)) :
    (∑ J, p J / (inputDivisor original x J : ℝ)) ≤
      (6 : ℝ) ^ ((original.profile x).2 - (relaxed.profile x).2) *
        ∑ J, q J / (inputDivisor relaxed x J : ℝ) := by
  let e := (original.profile x).2 - (relaxed.profile x).2
  let i := inputEmbedding h x
  let w : Inputs relaxed x → ℝ := fun J ↦ q J / (inputDivisor relaxed x J : ℝ)
  have hDivisor (J : Inputs original x) :
      (inputDivisor relaxed x (i J) : ℝ) =
        (6 : ℝ) ^ e * (inputDivisor original x J : ℝ) := by
    have hd := h.dropExponent_eq x J.val (Finset.mem_powerset.mp J.property)
    have he : inputDivisor relaxed x (i J) = 6 ^ e * inputDivisor original x J := by
      unfold inputDivisor
      change 6 ^ ((relaxed.freshNeighbors x).card - J.val.card) = _
      rw [hd, pow_add]
    exact_mod_cast he
  have hEach (J : Inputs original x) :
      p J / (inputDivisor original x J : ℝ) ≤ (6 : ℝ) ^ e * w (i J) := by
    have hDin : 0 < (inputDivisor original x J : ℝ) := by unfold inputDivisor; positivity
    calc
      _ ≤ q (i J) / (inputDivisor original x J : ℝ) :=
        div_le_div_of_nonneg_right (hCompare J) hDin.le
      _ = _ := by
        change _ = (6 : ℝ) ^ e * (q (i J) / (inputDivisor relaxed x (i J) : ℝ))
        rw [hDivisor]
        field_simp [hDin.ne', (pow_pos (by norm_num : (0 : ℝ) < 6) e).ne']
  calc
    _ ≤ ∑ J, (6 : ℝ) ^ e * w (i J) := Finset.sum_le_sum fun J _ ↦ hEach J
    _ = (6 : ℝ) ^ e * ∑ J ∈ Finset.univ.map i, w J := by
      rw [← Finset.mul_sum, Finset.sum_map]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun J _ _ ↦
        div_nonneg (hQ J) (Nat.cast_nonneg _)

private theorem profile_selected_eq (h : original.Relaxation relaxed) (x : V) :
    (relaxed.profile x).1 = (original.profile x).1 :=
  congrArg Finset.card (h.selectedAt_eq x)

private theorem gridTariff_drop_nondetached (b : Bool) (o c t : ℕ) (ho : 0 < o)
    (hc : o + c < 4) (ht : t ≤ c) :
    let a := gridTariff b o c
    let r := gridTariff b o t
    let f := (6 : ℚ) ^ (c - t)
    a.matrix * f ≤ r.matrix ∧ a.scalar * f ≤ r.scalar ∧
      a.cross * f ≤ r.cross ∧ a.signed * f ≤ r.signed := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  let i : Fin 4 := ⟨o - 1, by omega⟩
  let j : Fin 4 := ⟨c, by omega⟩
  let k : Fin 4 := ⟨t, by omega⟩
  have hi : i.val + 1 = o := by dsimp [i]; omega
  have hdeg : i.val + 1 + j.val < 4 := by simpa [j, hi] using hc
  have htariff := (dropTracedLegs b i j k hdeg.le hlt).2.2
  rw [ite_eq_left hdeg, hi] at htariff
  exact htariff

private theorem gridTariff_haar_mono_trace (b : Bool) (o c t : ℕ) (ho : 0 < o)
    (hc : o + c ≤ 4) (ht : t ≤ c) :
    (gridTariff b o c).haar ≤ (gridTariff b o t).haar := by
  rcases ht.eq_or_lt with rfl | hlt
  · rfl
  let i : Fin 4 := ⟨o - 1, by omega⟩
  let j : Fin 4 := ⟨c, by omega⟩
  let k : Fin 4 := ⟨t, by omega⟩
  have hi : i.val + 1 = o := by dsimp [i]; omega
  have hdeg : i.val + 1 + j.val ≤ 4 := by simpa [j, hi] using hc
  have htariff := (dropTracedLegs b i j k hdeg hlt).2.1
  rwa [hi] at htariff

private theorem gridTariff_drop_detached (b : Bool) (o c t : ℕ) (ho : 0 < o)
    (hc : o + c = 4) (ht : t < c) :
    (gridTariff b o c).detached * (6 : ℚ) ^ (c - t) ≤ (gridTariff b o t).matrix := by
  let i : Fin 4 := ⟨o - 1, by omega⟩
  let j : Fin 4 := ⟨c, by omega⟩
  let k : Fin 4 := ⟨t, by omega⟩
  have hi : i.val + 1 = o := by dsimp [i]; omega
  have hdeg : i.val + 1 + j.val = 4 := by simpa [j, hi] using hc
  have htariff := (dropTracedLegs b i j k hdeg.le ht).2.2
  simpa only [hi, j, k, hc, lt_self_iff_false, ite_false] using htariff

noncomputable section

/-- Product of the individually rounded spectator factors, before any
further rounding of the product. -/
def roundedHaarProduct (c : Cut G) (black : V → Bool) (x : V) : ℝ :=
  ∏ y ∈ spectators c x, ((gridTariff (black y) (c.profile y).1 (c.profile y).2).haar : ℝ)

theorem roundedHaarProduct_nonneg (c : Cut G) (black : V → Bool) (x : V) :
    0 ≤ roundedHaarProduct c black x := by
  apply Finset.prod_nonneg
  intro y _
  unfold gridTariff gridValue
  positivity

theorem roundedHaarProduct_le_of_relaxation (h : original.Relaxation relaxed)
    (black : V → Bool) (x : V) (hDegree : ∀ y, G.degree y ≤ 4) :
    roundedHaarProduct original black x ≤ roundedHaarProduct relaxed black x := by
  have hSpectators : spectators relaxed x = spectators original x := by
    rw [spectators, spectators, h.selected_eq]
  unfold roundedHaarProduct
  rw [hSpectators]
  refine Finset.prod_le_prod₀ (fun y _ ↦ by unfold gridTariff gridValue; positivity) (fun y _ ↦ ?_)
  rw [profile_selected_eq h]
  by_cases ho : (original.profile y).1 = 0
  · simp [ho, gridTariff, rationalTariff, haar]
  · have hsum := original.profile_fresh_sum y
    have hg := hDegree y
    have hbound : (original.profile y).1 + (original.profile y).2 ≤ 4 := by omega
    exact_mod_cast gridTariff_haar_mono_trace (black y) _ _ _ (Nat.pos_of_ne_zero ho)
      hbound (h.traced_le y)

private theorem scaledMixed_le {A B C A' B' C' X Y X' Y' F : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hX' : 0 ≤ X') (hY' : 0 ≤ Y') (hF : 0 ≤ F)
    (hX : X ≤ F * X') (hYle : Y ≤ F * Y')
    (hAF : A * F ≤ A') (hBF : B * F ≤ B') (hCF : C * F ≤ C') :
    A * X + B * Y + C * Real.sqrt (X * Y) ≤ A' * X' + B' * Y' + C' * Real.sqrt (X' * Y') := by
  have hRoot : Real.sqrt (X * Y) ≤ F * Real.sqrt (X' * Y') := by
    calc
      _ ≤ Real.sqrt ((F * X') * (F * Y')) :=
        Real.sqrt_le_sqrt (mul_le_mul hX hYle hY (mul_nonneg hF hX'))
      _ = _ := by
        rw [show (F * X') * (F * Y') = (F * F) * (X' * Y') by ring,
          Real.sqrt_mul (mul_nonneg hF hF), Real.sqrt_mul_self hF]
  have scaled {a a' x x' : ℝ} (ha : 0 ≤ a) (hx' : 0 ≤ x') (hx : x ≤ F * x')
      (ha' : a * F ≤ a') : a * x ≤ a' * x' :=
    (mul_le_mul_of_nonneg_left hx ha).trans (by rw [← mul_assoc]; gcongr)
  exact add_le_add (add_le_add (scaled hA hX' hX hAF) (scaled hB hY' hYle hBF))
    (scaled hC (Real.sqrt_nonneg _) hRoot hCF)

/-- Real charge using the table coefficients and no intermediate grid
rounding, including the discount charged at the root. -/
def roundedMixedCharge (c : Cut G) (black : V → Bool) (x : V)
    (v u : Inputs c x → ℝ) : ℝ :=
  let tariff := gridTariff (black x) (c.profile x).1 (c.profile x).2
  let X := ∑ J, v J / (inputDivisor c x J : ℝ)
  let Y := roundedHaarProduct c black x * ∑ J, u J / (inputDivisor c x J : ℝ)
  ((tariff.matrix : ℝ) * X + (tariff.scalar : ℝ) * Y +
    (tariff.cross : ℝ) * Real.sqrt (X * Y)) / (995 / 1000 : ℝ)

/-- For a root with both selected and fresh legs, the published tariff
absorbs the changed sum weights when old deletions are forgotten. -/
theorem roundedMixedCharge_le_of_relaxation (h : original.Relaxation relaxed)
    (black : V → Bool) (x : V) (hDegree : ∀ y, G.degree y ≤ 4)
    (ho : 0 < (original.profile x).1) (hfresh : (original.profile x).1 + (original.profile x).2 < 4)
    (v u : Inputs original x → ℝ) (vr ur : Inputs relaxed x → ℝ)
    (hU : ∀ J, 0 ≤ u J) (hVr : ∀ J, 0 ≤ vr J) (hUr : ∀ J, 0 ≤ ur J)
    (hVle : ∀ J, v J ≤ vr (inputEmbedding h x J))
    (hUle : ∀ J, u J ≤ ur (inputEmbedding h x J)) :
    roundedMixedCharge original black x v u ≤ roundedMixedCharge relaxed black x vr ur := by
  let f := (6 : ℝ) ^ ((original.profile x).2 - (relaxed.profile x).2)
  let U := ∑ J, u J / (inputDivisor original x J : ℝ)
  let Ur := ∑ J, ur J / (inputDivisor relaxed x J : ℝ)
  let H := roundedHaarProduct original black x
  let Hr := roundedHaarProduct relaxed black x
  have hU₀ : 0 ≤ U := Finset.sum_nonneg fun J _ ↦ div_nonneg (hU J) (Nat.cast_nonneg _)
  have hUr₀ : 0 ≤ Ur := Finset.sum_nonneg fun J _ ↦ div_nonneg (hUr J) (Nat.cast_nonneg _)
  have hVr₀ : 0 ≤ ∑ J, vr J / (inputDivisor relaxed x J : ℝ) :=
    Finset.sum_nonneg fun J _ ↦ div_nonneg (hVr J) (Nat.cast_nonneg _)
  have hH := roundedHaarProduct_le_of_relaxation h black x hDegree
  have hs := childSum_le_scaled_relaxation h x u ur hUr hUle
  have hYle : H * U ≤ f * (Hr * Ur) := by
    calc
      _ ≤ Hr * U := mul_le_mul_of_nonneg_right hH hU₀
      _ ≤ Hr * (f * Ur) := mul_le_mul_of_nonneg_left hs (roundedHaarProduct_nonneg _ _ _)
      _ = _ := by ring
  have htariff := gridTariff_drop_nondetached (black x) _ _ _ ho hfresh (h.traced_le x)
  unfold roundedMixedCharge
  rw [profile_selected_eq h]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine scaledMixed_le (F := f) ?_ ?_ ?_ (mul_nonneg (roundedHaarProduct_nonneg _ _ _) hU₀)
    hVr₀ (mul_nonneg (roundedHaarProduct_nonneg _ _ _) hUr₀) (by dsimp [f]; positivity)
    (childSum_le_scaled_relaxation h x v vr hVr hVle) hYle ?_ ?_ ?_
  · unfold gridTariff gridValue; positivity
  · unfold gridTariff gridValue; positivity
  · unfold gridTariff gridValue; positivity
  · dsimp [f]; exact_mod_cast htariff.1
  · dsimp [f]; exact_mod_cast htariff.2.1
  · dsimp [f]; exact_mod_cast htariff.2.2.1

/-- In the absence of spectators the signed tariff absorbs the same
change of subset weights as the mixed tariff. -/
theorem roundedSignedCharge_le_of_relaxation (h : original.Relaxation relaxed)
    (black : Bool) (x : V) (ho : 0 < (original.profile x).1)
    (hfresh : (original.profile x).1 + (original.profile x).2 < 4)
    (v : Inputs original x → ℝ) (vr : Inputs relaxed x → ℝ) (hVr : ∀ J, 0 ≤ vr J)
    (hv : ∀ J, v J ≤ vr (inputEmbedding h x J)) :
    ((gridTariff black (original.profile x).1 (original.profile x).2).signed : ℝ) *
      (∑ J, v J / (inputDivisor original x J : ℝ)) ≤
    ((gridTariff black (relaxed.profile x).1 (relaxed.profile x).2).signed : ℝ) *
      ∑ J, vr J / (inputDivisor relaxed x J : ℝ) := by
  rw [profile_selected_eq h]
  have htariff := gridTariff_drop_nondetached black _ _ _ ho hfresh (h.traced_le x)
  have hsum := childSum_le_scaled_relaxation h x v vr hVr hv
  refine (mul_le_mul_of_nonneg_left hsum (by unfold gridTariff gridValue; positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast htariff.2.2.2)
    (Finset.sum_nonneg fun J _ ↦ div_nonneg (hVr J) (Nat.cast_nonneg _))

/-- When relaxing a detached root restores fresh legs, the old detached
charge is covered by the relaxed matrix branch with no new selected edges. -/
theorem roundedDetachedCharge_le_of_relaxation (h : original.Relaxation relaxed)
    (black : V → Bool) (x : V) (hDegree : G.degree x ≤ 4) (ho : 0 < (original.profile x).1)
    (hDetached : (original.profile x).1 + (original.profile x).2 = 4)
    (hDrop : (relaxed.profile x).2 < (original.profile x).2)
    (v : ℝ) (vr ur : Inputs relaxed x → ℝ) (hVr : ∀ J, 0 ≤ vr J) (hUr : ∀ J, 0 ≤ ur J)
    (hv : v ≤ vr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩) :
    (((gridTariff (black x) (original.profile x).1 (original.profile x).2).detached : ℝ) * v) /
      (995 / 1000 : ℝ) ≤ roundedMixedCharge relaxed black x vr ur := by
  let e := (original.profile x).2 - (relaxed.profile x).2
  let J₀ : Inputs relaxed x := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let X := ∑ J, vr J / (inputDivisor relaxed x J : ℝ)
  let Y := roundedHaarProduct relaxed black x * ∑ J, ur J / (inputDivisor relaxed x J : ℝ)
  have hX₀ : 0 ≤ X := Finset.sum_nonneg fun J _ ↦ div_nonneg (hVr J) (Nat.cast_nonneg _)
  have hY₀ : 0 ≤ Y := mul_nonneg (roundedHaarProduct_nonneg _ _ _)
    (Finset.sum_nonneg fun J _ ↦ div_nonneg (hUr J) (Nat.cast_nonneg _))
  have hfresh : (original.freshNeighbors x).card = 0 := by
    have hsum := original.profile_fresh_sum x
    omega
  have hDiv : inputDivisor relaxed x J₀ = 6 ^ e := by
    have hExp := h.dropExponent_eq x ∅ (Finset.empty_subset _)
    simp only [Finset.card_empty, Nat.sub_zero, hfresh, Nat.add_zero] at hExp
    simp [inputDivisor, J₀, hExp, e]
  have hBranch : v ≤ (6 : ℝ)^e * X := by
    have hTerm : vr J₀ / (inputDivisor relaxed x J₀ : ℝ) ≤ X :=
      Finset.single_le_sum (f := fun J ↦ vr J / (inputDivisor relaxed x J : ℝ))
        (fun J _ ↦ div_nonneg (hVr J) (Nat.cast_nonneg _)) (Finset.mem_univ J₀)
    rw [hDiv, Nat.cast_pow, Nat.cast_ofNat] at hTerm
    exact hv.trans ((div_le_iff₀ (by positivity)).mp hTerm |>.trans_eq (mul_comm _ _))
  have hTariff := gridTariff_drop_detached (black x) _ _ _ ho hDetached hDrop
  unfold roundedMixedCharge
  rw [profile_selected_eq h]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ((gridTariff (black x) (original.profile x).1 (original.profile x).2).detached : ℝ) *
        ((6 : ℝ)^e * X) := mul_le_mul_of_nonneg_left hBranch (by unfold gridTariff gridValue; positivity)
    _ ≤ ((gridTariff (black x) (original.profile x).1 (relaxed.profile x).2).matrix : ℝ) * X := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [e]; exact_mod_cast hTariff) hX₀
    _ ≤ _ := by
      have hScalar : (0 : ℝ) ≤ (gridTariff (black x) (original.profile x).1 (relaxed.profile x).2).scalar := by
        unfold gridTariff gridValue; positivity
      have hCross : (0 : ℝ) ≤ (gridTariff (black x) (original.profile x).1 (relaxed.profile x).2).cross := by
        unfold gridTariff gridValue; positivity
      exact (le_add_of_nonneg_right (mul_nonneg hScalar hY₀)).trans
        (le_add_of_nonneg_right (mul_nonneg hCross (Real.sqrt_nonneg _)))

end

end PEPSProofs.ReadoutBorn.CheckerboardStar
