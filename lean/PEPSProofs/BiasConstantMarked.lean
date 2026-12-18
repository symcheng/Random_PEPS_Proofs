import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! The finite expansion in `bias:eq:markedidentity`. We index a support by its
ordinary vertices B, omitting both holes. Inverting the expansion gives a
canonical coefficient for any normalized set function. To identify an
independent marked-bond formula it suffices to verify the expansion on
subsets. No moment bound is assumed or proved here. -/

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [DecidableEq V]

/-- The numerator of the cross-ratio minus one. -/
def gap (F : Finset V → ℝ) (U : Finset V) (v w : V) : ℝ :=
  F (insert v (insert w U)) * F U - F (insert v U) * F (insert w U)

private theorem strict_of_mem_erase {A B : Finset V} (h : A ∈ B.powerset.erase B) :
    A ⊂ B := by
  obtain ⟨hne, ha⟩ := Finset.mem_erase.mp h
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ha, hne⟩

/-- Recursively remove every proper support, keeping its exact exterior factor. -/
def activity (F : Finset V → ℝ) (v w : V) (B : Finset V) : ℝ :=
  Finset.strongInductionOn (p := fun _ ↦ ℝ) B fun U ih ↦
    2 * gap F U v w - ∑ C ∈ (U.powerset.erase U).attach,
      ih C.val (strict_of_mem_erase C.property) * F (U \ C.val) ^ 2

theorem activity_eq (F : Finset V → ℝ) (v w : V) (B : Finset V) :
    activity F v w B =
      2 * gap F B v w - ∑ C ∈ B.powerset.erase B, activity F v w C * F (B \ C) ^ 2 := by
  unfold activity
  rw [Finset.strongInductionOn_eq]
  exact congrArg (2 * gap F B v w - ·)
    (Finset.sum_attach (B.powerset.erase B) fun C ↦ activity F v w C * F (B \ C) ^ 2)

/-- The two-hole expansion with the exterior kept at its actual value. -/
theorem marked_identity (F : Finset V → ℝ) (h0 : F ∅ = 1) (U : Finset V) (v w : V) :
    gap F U v w = ∑ B ∈ U.powerset, activity F v w B / 2 * F (U \ B) ^ 2 := by
  have hu : U ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [← Finset.sum_erase_add _ _ hu, Finset.sdiff_self, h0, one_pow, mul_one,
    activity_eq F v w U, add_sub_cancel]

/-- Local uniqueness. An expansion on subsets of B determines its coefficient at B. -/
theorem activity_eq_of_expansion (F : Finset V → ℝ) (h0 : F ∅ = 1) (v w : V)
    (T : Finset V → ℝ) (B : Finset V)
    (hexp : ∀ U ⊆ B, gap F U v w = ∑ A ∈ U.powerset, T A / 2 * F (U \ A) ^ 2) :
    activity F v w B = T B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hb : B ∈ B.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have he := (marked_identity F h0 B v w).symm.trans (hexp B (Finset.Subset.refl _))
    have hs : ∑ A ∈ B.powerset.erase B, activity F v w A / 2 * F (B \ A) ^ 2 =
        ∑ A ∈ B.powerset.erase B, T A / 2 * F (B \ A) ^ 2 := by
      refine Finset.sum_congr rfl fun A ha ↦ ?_
      have h := strict_of_mem_erase ha
      rw [ih A h (fun U hu ↦ hexp U (hu.trans h.1))]
    rw [← Finset.sum_erase_add _ _ hb, ← Finset.sum_erase_add _ (fun A ↦ T A / 2 *
      F (B \ A) ^ 2) hb, hs, Finset.sdiff_self, h0, one_pow, mul_one, mul_one] at he
    exact (div_left_inj' (two_ne_zero : (2 : ℝ) ≠ 0)).mp (add_left_cancel he)

/-- A multiplicative cut separates the two holes or contributes a common
exterior square to the two products in the gap. -/
private theorem gap_cut (F : Finset V → ℝ) (U L : Finset V) (v w : V)
    (hv : v ∈ L)
    (hcut : ∀ A ⊆ insert v (insert w U), F A = F (A ∩ L) * F (A \ L)) :
    gap F U v w = if w ∈ L then gap F (U ∩ L) v w * F (U \ L) ^ 2 else 0 := by
  have hu := (Finset.subset_insert w U).trans (Finset.subset_insert v _)
  unfold gap
  rw [hcut _ (Finset.Subset.refl _), hcut U hu,
    hcut _ (Finset.insert_subset_insert v (Finset.subset_insert w U)),
    hcut _ (Finset.subset_insert v (insert w U))]
  by_cases hw : w ∈ L
  · simp only [ite_eq_left hw, Finset.insert_inter_of_mem hv, Finset.insert_inter_of_mem hw,
      Finset.insert_sdiff_of_mem _ hv, Finset.insert_sdiff_of_mem _ hw]
    ring
  · simp only [ite_eq_right hw, Finset.insert_inter_of_mem hv, Finset.insert_inter_of_notMem hw,
      Finset.insert_sdiff_of_mem _ hv, Finset.insert_sdiff_of_notMem _ hw]
    ring

/-- On a multiplicative cut, the only coefficients needed are those entirely
on the side containing both holes. -/
private theorem marked_identity_cut (F : Finset V → ℝ) (h0 : F ∅ = 1)
    (U L : Finset V) (v w : V) (hv : v ∈ L)
    (hcut : ∀ A ⊆ insert v (insert w U), F A = F (A ∩ L) * F (A \ L)) :
    gap F U v w = ∑ A ∈ U.powerset,
      (if w ∈ L ∧ A ⊆ L then activity F v w A else 0) / 2 * F (U \ A) ^ 2 := by
  rw [gap_cut F U L v w hv hcut]
  by_cases hw : w ∈ L
  · rw [ite_eq_left hw, marked_identity F h0 (U ∩ L) v w, Finset.sum_mul]
    have hsub : (U ∩ L).powerset ⊆ U.powerset :=
      Finset.powerset_mono.mpr Finset.inter_subset_left
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · refine Finset.sum_congr rfl fun A ha ↦ ?_
      have hal := (Finset.subset_inter_iff.mp (Finset.mem_powerset.mp ha)).2
      have hdiff : (U \ A) \ L = U \ L := by
        ext x
        simp only [Finset.mem_sdiff]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hx ↦ h.2 (hal hx)⟩, h.2⟩⟩
      have hu := (Finset.subset_insert w U).trans (Finset.subset_insert v _)
      rw [ite_eq_left ⟨hw, hal⟩, hcut (U \ A) (Finset.sdiff_subset.trans hu),
        Finset.sdiff_inter_right_comm, hdiff, mul_pow, mul_assoc]
    · intro A ha hna
      have hn : ¬(w ∈ L ∧ A ⊆ L) :=
        fun h ↦ hna (Finset.mem_powerset.mpr (Finset.subset_inter (Finset.mem_powerset.mp ha) h.2))
      rw [ite_eq_right hn, zero_div, zero_mul]
  · simp [hw]

/-- A proper multiplicative cut kills the coefficient on the full support. -/
theorem activity_eq_zero_of_cut (F : Finset V → ℝ) (h0 : F ∅ = 1)
    (v w : V) (B L : Finset V) (hv : v ∈ L) (hproper : ¬insert v (insert w B) ⊆ L)
    (hcut : ∀ A ⊆ insert v (insert w B), F A = F (A ∩ L) * F (A \ L)) :
    activity F v w B = 0 := by
  have h := activity_eq_of_expansion F h0 v w
    (fun A ↦ if w ∈ L ∧ A ⊆ L then activity F v w A else 0) B
    (fun U hu ↦ marked_identity_cut F h0 U L v w hv
      (fun A ha ↦ hcut A (ha.trans (Finset.insert_subset_insert v
        (Finset.insert_subset_insert w hu)))))
  exact h.trans (ite_eq_right (fun hw ↦ hproper (Finset.insert_subset hv
    (Finset.insert_subset hw.1 hw.2))))

/-- If F factors across disjoint sets with no edge between them, then any
nonzero two-hole coefficient has connected induced support. -/
theorem activity_eq_zero_of_not_connected (F : Finset V → ℝ) (h0 : F ∅ = 1)
    (G : SimpleGraph V)
    (hmul : ∀ A D : Finset V, Disjoint A D → (∀ x ∈ A, ∀ y ∈ D, ¬G.Adj x y) →
      F (A ∪ D) = F A * F D)
    (v w : V) (B : Finset V)
    (hdisc : ¬(G.induce (↑(insert v (insert w B)) : Set V)).Connected) :
    activity F v w B = 0 := by
  classical
  let K := insert v (insert w B)
  let H := G.induce (K : Set V)
  let root : (K : Set V) := ⟨v, Finset.mem_insert_self _ _⟩
  let L := K.filter fun y ↦ ∃ hy : y ∈ K, H.Reachable root ⟨y, hy⟩
  have hv : v ∈ L := Finset.mem_filter.mpr ⟨root.property, root.property,
    SimpleGraph.Reachable.refl root⟩
  have hproper : ¬K ⊆ L := by
    intro h
    apply hdisc
    refine H.connected_iff_exists_forall_reachable.mpr ⟨root, ?_⟩
    intro y
    obtain ⟨_, hr⟩ := (Finset.mem_filter.mp (h y.property)).2
    exact hr
  refine activity_eq_zero_of_cut F h0 v w B L hv hproper ?_
  intro A ha
  have hsep : ∀ x ∈ A ∩ L, ∀ y ∈ A \ L, ¬G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxK, hr⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    have hyK : y ∈ K := ha (Finset.mem_sdiff.mp hy).1
    have he : H.Adj ⟨x, hxK⟩ ⟨y, hyK⟩ := hxy
    exact (Finset.mem_sdiff.mp hy).2
      (Finset.mem_filter.mpr ⟨hyK, hyK, hr.trans he.reachable⟩)
  have h := hmul _ _ (Finset.disjoint_sdiff_inter A L).symm hsep
  rwa [Finset.union_comm, Finset.sdiff_union_inter] at h

/-- Ordinary vertex sets B whose extension by the two holes is connected. -/
def connectedSupports (G : SimpleGraph V) (U : Finset V) (v w : V) : Finset (Finset V) := by
  classical
  exact U.powerset.filter fun B ↦ (G.induce (↑(insert v (insert w B)) : Set V)).Connected

@[simp] theorem mem_connectedSupports {G : SimpleGraph V} {U : Finset V} {v w : V}
    {B : Finset V} :
    B ∈ connectedSupports G U v w ↔
      B ⊆ U ∧ (G.induce (↑(insert v (insert w B)) : Set V)).Connected := by
  classical
  simp only [connectedSupports, Finset.mem_filter, Finset.mem_powerset]

/-- Connected-support form of the two-hole expansion. For holes outside U,
B corresponds to K = B ∪ {v,w}, with U \ K = U \ B. -/
theorem marked_identity_connected (F : Finset V → ℝ) (h0 : F ∅ = 1)
    (G : SimpleGraph V)
    (hmul : ∀ A D : Finset V, Disjoint A D → (∀ x ∈ A, ∀ y ∈ D, ¬G.Adj x y) →
      F (A ∪ D) = F A * F D)
    (U : Finset V) (v w : V) :
    gap F U v w = ∑ B ∈ connectedSupports G U v w, activity F v w B / 2 * F (U \ B) ^ 2 := by
  rw [marked_identity F h0 U v w]
  symm
  apply Finset.sum_subset
  · exact fun _ h ↦ Finset.mem_powerset.mpr (mem_connectedSupports.mp h).1
  · intro B hb hn
    have hdisc : ¬(G.induce (↑(insert v (insert w B)) : Set V)).Connected :=
      fun h ↦ hn (mem_connectedSupports.mpr ⟨Finset.mem_powerset.mp hb, h⟩)
    rw [activity_eq_zero_of_not_connected F h0 G hmul v w B hdisc, zero_div, zero_mul]

/-- Locality. Only the values of F inside the proposed support are used. -/
theorem activity_congr {F F' : Finset V → ℝ} {v w : V} {B : Finset V}
    (h : ∀ A ⊆ insert v (insert w B), F A = F' A) :
    activity F v w B = activity F' v w B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hb := (Finset.subset_insert w B).trans (Finset.subset_insert v _)
    have hg : gap F B v w = gap F' B v w := by
      unfold gap
      rw [h _ (Finset.Subset.refl _), h B hb,
        h _ (Finset.insert_subset_insert v (Finset.subset_insert w B)),
        h _ (Finset.subset_insert v (insert w B))]
    rw [activity_eq F, activity_eq F', hg]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun A ha ↦ ?_)
    have hs := strict_of_mem_erase ha
    rw [h (B \ A) (Finset.sdiff_subset.trans hb),
      ih A hs (fun C hc ↦ h C (hc.trans
        (Finset.insert_subset_insert v (Finset.insert_subset_insert w hs.1))))]

end PEPSProofs.BiasConstant
