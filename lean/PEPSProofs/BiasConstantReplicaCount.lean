import PEPSProofs.BiasConstantReplicaGraph

/-! Count the possible assignments at fixed union and fixed spin field.
Unmarked labels are pinned to the all-zero value. -/

noncomputable section

namespace PEPSProofs.BiasConstant

open SimpleGraph PartialSpin

variable {V : Type*} [DecidableEq V]

def edgeChoices (p : V → ActivePair) (e : Sym2 V) : Finset BondBits :=
  Finset.univ.filter fun z ↦ z ≠ 0 ∧ ∀ v ∈ e.toFinset, Fits (p v).val z.1 z.2

theorem edgeChoices_pair (p : V → ActivePair) (u v : V) :
    edgeChoices p s(u,v) = markedChoices (p u) (p v) := by
  ext z
  simp [edgeChoices, markedChoices, Sym2.toFinset_mk_eq]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : Ports G) (p : V → ActivePair) (F : Finset (Sym2 V))

def compatibleConfigs : Finset (ReplicaConfig V) :=
  (replicaConfigs G).filter fun z ↦ marks z = F ∧ ∀ v, P.Accepts z v (p v).val

theorem compatible_edge {z : ReplicaConfig V} (hz : z ∈ compatibleConfigs P p F)
    {e : Sym2 V} (he : e ∈ F) : z.2 e ∈ edgeChoices p e := by
  obtain ⟨hz', hF, ha⟩ := Finset.mem_filter.mp hz
  rw [← hF] at he
  have hG := ((mem_spanningSets G).mp (marks_spanning hz')).1 he
  obtain ⟨u,v⟩ := e
  have huv : G.Adj u v := mem_edgeFinset.mp hG
  rw [edgeChoices_pair]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, (ha u).edge huv, ?_⟩
  have hr := (ha v).edge huv.symm
  rw [Sym2.eq_swap] at hr
  exact hr

theorem compatibleConfigs_card :
    (compatibleConfigs P p F).card ≤ (∏ v, (physicalChoices (p v)).card) *
      ∏ e ∈ F, (edgeChoices p e).card := by
  let E (e : Sym2 V) := if e ∈ F then edgeChoices p e else {0}
  let A := (Fintype.piFinset fun v ↦ physicalChoices (p v)) ×ˢ Fintype.piFinset E
  have hsub : compatibleConfigs P p F ⊆ A := by
    intro z hz
    obtain ⟨_, hF, ha⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun v ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha v).physical⟩), Fintype.mem_piFinset.mpr ?_⟩
    intro e
    unfold E
    split
    · exact compatible_edge P p F hz ‹_›
    · apply Finset.mem_singleton.mpr
      by_contra hn
      exact ‹e ∉ F› (hF ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hn⟩ : e ∈ marks z))
  refine (Finset.card_le_card hsub).trans_eq ?_
  have he (e : Sym2 V) : (E e).card = if e ∈ F then (edgeChoices p e).card else 1 := by
    unfold E
    split <;> simp
  simp only [A, Finset.card_product, Fintype.card_piFinset, he, Finset.prod_ite_mem,
    Finset.univ_inter]

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeChoices_le {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ((edgeChoices p e).card : ℝ) ≤ model.bond (encodePair ∘ p) e := by
  obtain ⟨u, v⟩ := e
  have huv : G.Adj u v := he
  change ((edgeChoices p s(u,v)).card : ℝ) ≤ model.bond (encodePair ∘ p) s(u,v)
  rw [edgeChoices_pair, partial_bond _ huv.ne]
  exact Nat.cast_le.mpr (markedChoices_le (p u) (p v))

theorem physical_charge_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 1152) (q : ActivePair) :
    ((physicalChoices q).card : ℝ) * t ^ q.val.1.card ≤
      1 / 1152 * model.A (encodePair q) := by
  have hl : 1 ≤ q.val.1.card := by
    rw [← size_encodePair]
    exact (site_bounds _).1
  rw [partial_site_cost, size_encodePair]
  have h : ((physicalChoices q).card : ℝ) ≤
      1 + (common (data (encodePair q)) (site 194) : ℝ) := by
    exact_mod_cast physicalChoices_le q
  refine (mul_le_mul h (pow_le_pow_left₀ ht hu _) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hl]

def spinWeight (x : V → Spin) (F : Finset (Sym2 V)) : ℝ :=
  (∏ v, model.A (x v)) * ∏ e ∈ F, model.bond x e

theorem compatible_charge_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 1152)
    (hF : F ∈ spanningSets G) :
    ((compatibleConfigs P p F).card : ℝ) * (∏ v, t ^ (p v).val.1.card) ≤
      (1 / 1152 : ℝ) ^ Fintype.card V * spinWeight (encodePair ∘ p) F := by
  have he := ((mem_spanningSets G).mp hF).1
  have hcount := Nat.cast_le (α := ℝ) |>.mpr (compatibleConfigs_card P p F)
  push_cast at hcount
  refine (mul_le_mul_of_nonneg_right hcount
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ht _)).trans ?_
  rw [mul_right_comm, ← Finset.prod_mul_distrib, spinWeight, ← mul_assoc]
  refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
    (fun e h ↦ edgeChoices_le p (mem_edgeFinset.mp (he h)))) (by positivity) ?_
  · simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Function.comp_apply]
      using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
        (fun v _ ↦ physical_charge_le ht hu (p v))
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ model.A_nonneg _)

theorem spinWeight_nonneg (x : V → Spin) : 0 ≤ spinWeight x F := by
  refine mul_nonneg (Finset.prod_nonneg fun v _ ↦ model.A_nonneg _) ?_
  refine Finset.prod_nonneg fun e _ ↦ ?_
  obtain ⟨u,v⟩ := e
  exact mul_nonneg (model.B_nonneg (x u) (x v)) (Finset.prod_nonneg fun _ _ ↦ model.w_nonneg _)

instance (p : Pair4) : Decidable (MeetsBoth p) := by
  unfold MeetsBoth
  infer_instance

theorem active_spin_sum_le :
    (∑ p : V → ActivePair, spinWeight (encodePair ∘ p) F) ≤ model.spinSum F := by
  classical
  let f : (V → ActivePair) → (V → Spin) := fun p ↦ encodePair ∘ p
  have hi : Function.Injective f := fun _ _ h ↦ funext fun v ↦ encodePair.injective (congrFun h v)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ spinWeight x F)
    (Finset.subset_univ (Finset.univ.image f)) (fun x _ _ ↦ spinWeight_nonneg F x)
  rw [Finset.sum_image hi.injOn] at h
  exact h

def replicaCharge (t : ℝ) (z : ReplicaConfig V) : ℝ :=
  if ∀ v, P.Accepts z v (p v).val then ∏ v, t ^ (p v).val.1.card else 0

theorem charge_by_union (t : ℝ) :
    (∑ z ∈ replicaConfigs G, replicaCharge P p t z) =
      ∑ F ∈ spanningSets G, ((compatibleConfigs P p F).card : ℝ) *
        ∏ v, t ^ (p v).val.1.card := by
  have hm (z) (hz : z ∈ replicaConfigs G) : marks z ∈ spanningSets G := marks_spanning hz
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [replicaCharge, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
    nsmul_eq_mul, compatibleConfigs]

theorem total_charge_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 1152) :
    (∑ z ∈ replicaConfigs G, ∑ p : V → ActivePair, replicaCharge P p t z) ≤
      (1 / 1152 : ℝ) ^ Fintype.card V * ∑ F ∈ spanningSets G, model.spinSum F := by
  rw [Finset.sum_comm]
  simp_rw [charge_by_union]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  refine (Finset.sum_le_sum (fun p _ ↦ compatible_charge_le P p F ht hu hF)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (active_spin_sum_le F) (by positivity)

end PEPSProofs.BiasConstant
