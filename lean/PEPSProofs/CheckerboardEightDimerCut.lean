import PEPSProofs.CheckerboardEightDimerCharge
import PEPSProofs.CheckerboardEightOrdinary
import PEPSProofs.CheckerboardNineActive
import PEPSProofs.ReadoutDeletionEightDimerDimensionTariff

/-! Transfer the actual masked two-site integrals to the worst permitted rows.
An absent partner closes one extra leg irrespective of its measurement history. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open scoped ENNReal
open FrontierFive.Cut
open CheckerboardNine (mark Fourth ActiveCut)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ} {H K : Finset V}

attribute [local instance] ReadoutGraphDimer.endpointClosedFintype

omit [Fintype V] in
theorem mark_le (hHK : H ⊆ K) (v : V) : mark H v ≤ mark K v := by
  by_cases hv : v ∈ H
  · simp [mark, hv, hHK hv]
  simp [mark, hv]

omit [Fintype V] in
theorem dim_le (hD : 8 ≤ D) (hHK : H ⊆ K) (v : V) (i : ℕ) :
    dim i (mark K v) ≤ (2 - mark H v) * D ^ i := by
  apply Nat.mul_le_mul (Nat.sub_le_sub_left (mark_le hHK v) 2) (Nat.pow_le_pow_left hD i)

theorem active_bound (ht : SmallChecked) (hD : 8 ≤ D) (ha : ActiveCut G D)
    {R : Finset V} (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (hc : Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i)
    (hd : Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j)
    (hf : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R)
    (hr : Disjoint R P.sites) (hHK : H ⊆ K) (y : H → Fin 2) (B : Finset V)
    (hB : P.sites ⊆ B) (hm : mark K P.left + mark K P.right ≤ 1) :
    Fourth G D H y B R (R ∪ P.sites)
      (ENNReal.ofReal (charge i j (mark K P.left) (mark K P.right))) := by
  have hm' := (Nat.add_le_add (mark_le hHK P.left) (mark_le hHK P.right)).trans hm
  refine (ha H y B R P S i j hB hr hi hij hj hm' hc hd hf).weaken ?_
  refine le_trans ?_ (charge_active ht hi hij hm)
  exact readoutDimerDimensionMoment_mono
    (lt_of_lt_of_le (by decide) (dim_eight hi (by omega)))
    (lt_of_lt_of_le (by decide) (dim_eight (hi.trans hij) (by omega)))
    (by decide) (dim_le hD hHK _ _) (dim_le hD hHK _ _) hD (by norm_num)

theorem inactive_bound (hD : 8 ≤ D) (H : Finset V) (y : H → Fin 2) (B R : Finset V)
    (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (a b : Fin 2) (hab : a ≠ b) (hw : (P.vertex b).val ∉ B)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hk : i ≤ k)
    (hc : Fintype.card (P.RestrictedEndpointBoundary a (fun e ↦ e ∈ S)) = k)
    (hf : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R)
    (hr : Disjoint R P.sites) :
    Fourth G D H y B R (R ∪ P.sites)
      (ENNReal.ofReal (charge i j 1 0)) := by
  let v := (P.vertex a).val
  let w := (P.vertex b).val
  have hs : P.sites = {v, w} := by
    fin_cases a <;> fin_cases b <;> first | contradiction | rfl | exact Finset.pair_comm _ _
  have hvw : v ≠ w := fun h ↦ hab (P.vertex.injective (Subtype.ext h))
  have hv : v ∉ R := fun h ↦ Finset.disjoint_left.mp hr h (by simp [hs])
  let T := Finset.univ \ insert w R
  obtain ⟨F, hF, hClosed⟩ := P.inactivePartner_closedLegs hab T (by simp [T, w]) S
    (fun e he z hz h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (hf e he z hz)))
  rw [hc] at hF
  have hlegs : ReadoutEightClosedLegs G v (insert w R) F := by
    intro e he
    obtain ⟨u, hn, hu, h⟩ := hClosed e he
    exact ⟨u, hn, by simpa only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hu, h⟩
  have hpow : 8 ^ (i + 1) ≤ D ^ F.card :=
    (Nat.pow_le_pow_left hD _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hn : dim (i+1) 1 ≤ (if v ∈ H then 1 else 2) * D ^ F.card := by
    simp only [dim, Nat.reduceSub, one_mul]
    split <;> omega
  have hl : 4 < dim (i+1) 1 := lt_of_lt_of_le (by decide) (dim_eight (by omega) le_rfl)
  have ht := fourth_closed (by omega : D ≠ 0) H y B v (by simp [hvw, hv]) F hlegs hl hn
  apply Fourth.off_ball hw
  rw [show R ∪ P.sites = insert v (insert w R) by rw [hs, Finset.union_insert, Finset.union_singleton]]
  exact ht.weaken (ENNReal.ofReal_le_ofReal (charge_inactive hi hij))

theorem dimer_of_active (ht : SmallChecked) (hD : 8 ≤ D) (ha : ActiveCut G D)
    (hHK : H ⊆ K) (y : H → Fin 2) (B : Finset V)
    (hK : ∀ x z, G.Adj x z → mark K x + mark K z = 1) :
    DimerBound G D H K y B := by
  intro R P S i j hi hij hj hc hd hf hr
  have hm := hK _ _ P.adjacent
  have href := active_bound ht hD ha P S hi hij hj hc hd hf hr
    (Finset.Subset.refl ∅) (fun _ ↦ 0) Finset.univ (Finset.subset_univ _) (by simp [mark])
  simp only [mark, Finset.notMem_empty, ↓reduceIte] at href
  rw [CheckerboardNine.mark_inter, hm]
  by_cases hb : P.sites ⊆ B
  · have h := active_bound ht hD ha P S hi hij hj hc hd hf hr hHK y B hb hm.le
    exact ⟨_, _, h, href, pay_pair hi hij hj hm⟩
  have ho : P.left ∉ B ∨ P.right ∉ B := by
    by_contra! h
    exact hb (by simp [ReadoutGraphDimer.sites, Finset.insert_subset_iff, h.1, h.2])
  have h : Fourth G D H y B R (R ∪ P.sites) (ENNReal.ofReal (charge i j 1 0)) := by
    rcases ho with hL | hR
    · exact inactive_bound hD H y B R P S 1 0 (by decide) hL hi hij hij hd hf hr
    exact inactive_bound hD H y B R P S 0 1 (by decide) hR hi hij le_rfl hc hf hr
  exact ⟨_, _, h, href, pay_pair hi hij hj (m := 1) (n := 0) rfl⟩

end PEPSProofs.ReadoutBorn.CheckerboardEight
