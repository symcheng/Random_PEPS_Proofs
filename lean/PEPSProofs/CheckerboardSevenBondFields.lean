import PEPSProofs.CheckerboardSevenBondFourth
import PEPSProofs.ReadoutWickEightCount

/-! Surviving pairs, mask recovery and the allowed eight-slot spin fields. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {B S : Finset V} {r : V}

abbrev FourMasks (B S : Finset V) (r : V) := Fin 4 → Masks B S r

def combined (m : FourMasks B S r) : V → Finset (Fin 8) :=
  masksEight (fun i x ↦ (m i x).val)

omit [Fintype V] in
theorem combined_mem (m : FourMasks B S r) (v : V) (k : Fin 4) (j : Fin 2) :
    wickEightReplicaIndex k j ∈ combined m v ↔ j ∈ (m k v).val := by
  let M (i : Fin 4) (x : V) := (m i x).val
  let U := wickJoinMasks (M 0) (M 1)
  let W := wickJoinMasks (M 2) (M 3)
  have a := mem_wickJoinMasks_first U W v
  have b := mem_wickJoinMasks_second U W v
  fin_cases k <;> fin_cases j
  · exact (a 0).trans (mem_wickJoinMasks_first (M 0) (M 1) v 0)
  · exact (a 1).trans (mem_wickJoinMasks_first (M 0) (M 1) v 1)
  · exact (a 2).trans (mem_wickJoinMasks_second (M 0) (M 1) v 0)
  · exact (a 3).trans (mem_wickJoinMasks_second (M 0) (M 1) v 1)
  · exact (b 0).trans (mem_wickJoinMasks_first (M 2) (M 3) v 0)
  · exact (b 1).trans (mem_wickJoinMasks_first (M 2) (M 3) v 1)
  · exact (b 2).trans (mem_wickJoinMasks_second (M 2) (M 3) v 0)
  · exact (b 3).trans (mem_wickJoinMasks_second (M 2) (M 3) v 1)

abbrev Spins (m : FourMasks B S r) := (v : V) → Equiv.Perm (combined m v)

def survives (m : FourMasks B S r) (π : Spins m) := ∀ v, (π v).support = Finset.univ

def spinField (m : FourMasks B S r) (π : Spins m) : V → WickEightSpin :=
  fun v ↦ Equiv.Perm.ofSubtype (π v)

omit [Fintype V] in
theorem slot_moved (m : FourMasks B S r) (π : Spins m) (hs : survives m π)
    (v : V) (k : Fin 4) (j : Fin 2) :
    wickEightReplicaIndex k j ∈ (spinField m π v).support ↔ j ∈ (m k v).val := by
  rw [spinField, support_ofSubtype_eq_mask _ (hs v), combined_mem]

omit [Fintype V] in
theorem spinField_unique {m n : FourMasks B S r} {π : Spins m} {τ : Spins n}
    (hπ : survives m π) (hτ : survives n τ) (he : spinField m π = spinField n τ) :
    (⟨m, π⟩ : Σ t : FourMasks B S r, Spins t) = ⟨n, τ⟩ := by
  have hm : m = n := by
    funext k v
    apply Subtype.ext
    ext j
    rw [← slot_moved m π hπ, ← slot_moved n τ hτ, he]
  subst n
  have hp : π = τ := by
    funext v
    exact Equiv.Perm.ofSubtype_injective (congrFun he v)
  rw [hp]

theorem spinField_mem (hr : r ∈ S) (m : FourMasks B S r) (π : Spins m) (hs : survives m π) :
    spinField m π ∈ wickEightSupportFields S := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩
    rw [slot_moved m π hs, slot_moved m π hs]
    obtain ⟨j, hj⟩ := wickPairMask_nonempty hv (m k v).property
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  intro v hv
  have hem (k : Fin 4) := wickPairMask_eq_empty hr hv (m k v).property
  apply Equiv.Perm.support_eq_empty_iff.mp
  rw [spinField, support_ofSubtype_eq_mask _ (hs v)]
  exact wickJoinMasks_eq_empty (wickJoinMasks_eq_empty (hem 0) (hem 1))
    (wickJoinMasks_eq_empty (hem 2) (hem 3))

omit [Fintype V] in
theorem spinField_outside (hr : r ∈ B) (m : FourMasks B S r) (π : Spins m)
    (hs : survives m π) {v : V} (hv : v ∈ S) (hb : v ∉ B) (k : Fin 4) :
    spinField m π v (wickEightReplicaIndex k 0) ≠ wickEightReplicaIndex k 0 ∧
      spinField m π v (wickEightReplicaIndex k 1) = wickEightReplicaIndex k 1 := by
  have hv' : v ≠ r := fun e ↦ hb (e.symm ▸ hr)
  have hm : (m k v).val = {0} := by
    simpa only [wickPairMasks, hv', hv, hb, ite_false, ite_true, Finset.mem_singleton]
      using (m k v).property
  rw [← Equiv.Perm.mem_support, ← Equiv.Perm.notMem_support, slot_moved m π hs,
    slot_moved m π hs, hm]
  simp

def physical (w : V → Fin 8 → Fin 2 → ℝ) (m : FourMasks B S r) (π : Spins m) :=
  ∏ v, wickReplicaCoefficient (w v) (combined m v) (π v)

theorem physical_survives (w : V → Fin 8 → Fin 2 → ℝ) (m : FourMasks B S r) (π : Spins m)
    (hp : physical w m π ≠ 0) : survives m π := by
  intro v
  by_contra hn
  apply hp
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [wickReplicaCoefficient, ite_eq_right hn]

theorem siteSpin_count (hr : r ∈ S) (w : V → Fin 8 → Fin 2 → ℝ)
    {v : V} (hv : v ∈ S) :
    let I := (Σ m : FourMasks B S r, Spins m)
    let ok := Finset.univ.filter (fun i : I ↦ physical w i.1 i.2 ≠ 0)
    (ok.image (fun i ↦ spinField i.1 i.2 v)).card ≤ 37577 := by
  intro I ok
  rw [← wickEightSpinStates_card]
  apply Finset.card_le_card
  intro σ hσ
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hσ
  have hs := physical_survives w i.1 i.2 (Finset.mem_filter.mp hi).2
  exact (Finset.mem_filter.mp (spinField_mem hr i.1 i.2 hs)).2.1 v hv

abbrev FieldIndex (B S : Finset V) (r : V) := Σ m : FourMasks B S r, Spins m

def retained (w : V → Fin 8 → Fin 2 → ℝ) (B S : Finset V) (r : V) :=
  Finset.univ.filter (fun i : FieldIndex B S r ↦ physical w i.1 i.2 ≠ 0)

theorem retained_inj (w : V → Fin 8 → Fin 2 → ℝ) (B S : Finset V) (r : V) :
    Set.InjOn (fun i : FieldIndex B S r ↦ spinField i.1 i.2) (↑(retained w B S r)) := by
  rintro ⟨m, π⟩ hi ⟨n, τ⟩ hj he
  have ha := physical_survives w m π (Finset.mem_filter.mp hi).2
  have hb := physical_survives w n τ (Finset.mem_filter.mp hj).2
  exact spinField_unique ha hb he

/-- No multiplicity for the independently chosen masks after passing to fields. -/
theorem field_sum_le (hr : r ∈ S) (w : V → Fin 8 → Fin 2 → ℝ)
    (g : (V → WickEightSpin) → ℂ) (F : (V → WickEightSpin) → ℝ)
    (hF : ∀ σ, 0 ≤ F σ)
    (hb : ∀ (m : FourMasks B S r) (π : Spins m), survives m π →
      ‖physical w m π * g (spinField m π)‖ ≤ F (spinField m π)) :
    ‖∑ m : FourMasks B S r, ∑ π : Spins m, physical w m π * g (spinField m π)‖ ≤
      ∑ σ ∈ wickEightSupportFields S, F σ := by
  let t (i : FieldIndex B S r) := physical w i.1 i.2 * g (spinField i.1 i.2)
  let ok := retained w B S r
  have hs (i) (hi : i ∈ ok) := physical_survives w i.1 i.2 (Finset.mem_filter.mp hi).2
  have hinj := retained_inj w B S r
  have he : ∑ i ∈ ok, t i = ∑ i, t i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn ↦ ?_
    have hz : physical w i.1 i.2 = 0 :=
      Classical.byContradiction fun h ↦ hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    exact mul_eq_zero_of_left hz _
  have hsub : ok.image (fun i ↦ spinField i.1 i.2) ⊆ wickEightSupportFields S :=
    Finset.image_subset_iff.mpr fun i hi ↦ spinField_mem hr i.1 i.2 (hs i hi)
  calc
    _ = ‖∑ i, t i‖ := congrArg norm (Fintype.sum_sigma t).symm
    _ = ‖∑ i ∈ ok, t i‖ := congrArg norm he.symm
    _ ≤ ∑ i ∈ ok, ‖t i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ ok, F (spinField i.1 i.2) :=
      Finset.sum_le_sum fun i hi ↦ hb i.1 i.2 (hs i hi)
    _ = ∑ σ ∈ ok.image (fun i ↦ spinField i.1 i.2), F σ := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ ↦ hF σ)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
