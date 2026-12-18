import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Weighted counting for configurations in which each point forces a local cluster. -/

noncomputable section


namespace PEPSProofs.AmplitudeFinitePowers

variable {E : Type*} [DecidableEq E] {small large : E → Finset E} {k m : ℕ}

/-- Select disjoint small neighborhoods. Their enlargements cover F,
and each selected center accounts for at least k distinct elements. -/
theorem packing (F : Finset E) (hs : ∀ e, e ∈ small e)
    (hl : ∀ e f, ¬Disjoint (small e) (small f) → small e ⊆ large f)
    (hk : ∀ e ∈ F, k ≤ (F ∩ small e).card) :
    ∃ X ⊆ F, F ⊆ X.biUnion large ∧ k * X.card ≤ F.card := by
  classical
  let T := F.powerset.filter fun X : Finset E ↦ (X : Set E).PairwiseDisjoint small
  obtain ⟨X, hX, hmax⟩ := T.exists_max_image Finset.card ⟨∅, by simp [T]⟩
  obtain ⟨hsub, hd⟩ := Finset.mem_filter.mp hX
  have hx := Finset.mem_powerset.mp hsub
  refine ⟨X, hx, ?_, ?_⟩
  · intro e he
    by_contra hn
    have hdis (f : E) (hf : f ∈ X) : Disjoint (small e) (small f) :=
      Classical.byContradiction fun h ↦ hn (Finset.mem_biUnion.mpr ⟨f, hf, hl e f h (hs e)⟩)
    have ho : e ∉ X := fun h ↦ Finset.disjoint_left.mp (hdis e h) (hs e) (hs e)
    have hi : insert e X ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hx), ?_⟩
      rw [Finset.coe_insert]
      exact hd.insert_of_notMem ho hdis
    exact (Nat.not_succ_le_self _) (by simpa only [Finset.card_insert_of_notMem ho] using hmax _ hi)
  · have hdis : (X : Set E).PairwiseDisjoint (fun e ↦ F ∩ small e) :=
      fun _ ha _ hb hab ↦ (hd ha hb hab).mono Finset.inter_subset_right Finset.inter_subset_right
    calc
      _ = ∑ _ ∈ X, k := by simp [mul_comm]
      _ ≤ ∑ e ∈ X, (F ∩ small e).card := Finset.sum_le_sum fun e h ↦ hk e (hx h)
      _ = _ := (Finset.card_biUnion hdis).symm
      _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)

theorem packing_fiber (X : Finset E) (family : Finset (Finset E))
    (hm : ∀ e, (large e).card ≤ m) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (∑ F ∈ family, if F ⊆ X.biUnion large then q ^ (k * X.card) else 0) ≤
      ((2 : ℝ) ^ m * q ^ k) ^ X.card := by
  have hs : family.filter (fun F ↦ F ⊆ X.biUnion large) ⊆ (X.biUnion large).powerset :=
    fun _ h ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp h).2
  have hc : (X.biUnion large).card ≤ m * X.card := by
    refine Finset.card_biUnion_le.trans ?_
    simpa [mul_comm] using (Finset.sum_le_sum (s := X) (fun e _ ↦ hm e))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_pow, ← pow_mul, ← pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hb := Finset.card_le_card hs
  rw [Finset.card_powerset] at hb
  exact_mod_cast hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hc)

theorem packing_sum (family : Finset (Finset E)) (U : Finset E)
    (hu : ∀ F ∈ family, F ⊆ U) (hs : ∀ e, e ∈ small e)
    (hl : ∀ e f, ¬Disjoint (small e) (small f) → small e ⊆ large f)
    (hm : ∀ e, (large e).card ≤ m)
    (hk : ∀ F ∈ family, ∀ e ∈ F, k ≤ (F ∩ small e).card)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ F ∈ family, q ^ F.card) ≤ Real.exp (U.card * ((2 : ℝ) ^ m * q ^ k)) := by
  let w := fun (X F : Finset E) ↦ if F ⊆ X.biUnion large then q ^ (k * X.card) else 0
  let a := (2 : ℝ) ^ m * q ^ k
  calc
    _ ≤ ∑ F ∈ family, ∑ X ∈ U.powerset, w X F := by
      refine Finset.sum_le_sum fun F hf ↦ ?_
      obtain ⟨X, hx, hc, hb⟩ := packing F hs hl (hk F hf)
      have hX : X ∈ U.powerset := Finset.mem_powerset.mpr (hx.trans (hu F hf))
      refine le_trans ?_ (Finset.single_le_sum (f := fun X ↦ w X F) ?_ hX)
      · simp only [w, hc, ↓reduceIte]
        exact pow_le_pow_of_le_one hq hq1 hb
      · intro Y _
        unfold w
        split <;> positivity
    _ = ∑ X ∈ U.powerset, ∑ F ∈ family, w X F := Finset.sum_comm
    _ ≤ ∑ X ∈ U.powerset, a ^ X.card :=
      Finset.sum_le_sum fun X _ ↦ packing_fiber X family hm hq k
    _ = (a + 1) ^ U.card := by
      rw [← Finset.prod_const, Finset.prod_add_one]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_const _).symm
    _ ≤ Real.exp a ^ U.card :=
      pow_le_pow_left₀ (by unfold a; positivity) (Real.add_one_le_exp _) _
    _ = _ := (Real.exp_nat_mul _ _).symm

end PEPSProofs.AmplitudeFinitePowers
