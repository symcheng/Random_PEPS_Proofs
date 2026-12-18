import PEPSProofs.ReadoutWickEightRows
import Mathlib.Logic.Equiv.Fin.Basic

/-! Relabel the four replica pairs and swap the two copies inside each pair. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

theorem finProdFinEquiv_pair (p : Fin 4) (b : Fin 2) :
    finProdFinEquiv (p, b) = wickEightReplicaIndex p b := by
  apply Fin.ext
  dsimp [finProdFinEquiv, wickEightReplicaIndex]
  omega

/-- Relabel the four pairs, with an independent permutation within each pair. -/
def wickEightPairRelabel (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2)) : WickEightSpin :=
  let relabel : Equiv.Perm (Fin 4 × Fin 2) :=
    { toFun := fun x ↦ (p x.1, u x.1 x.2)
      invFun := fun x ↦ (p.symm x.1, (u (p.symm x.1)).symm x.2)
      left_inv := by rintro ⟨i, b⟩; simp
      right_inv := by rintro ⟨i, b⟩; simp }
  finProdFinEquiv.symm.trans (relabel.trans finProdFinEquiv)

theorem wickEightPairRelabel_apply (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
    (i : Fin 4) (b : Fin 2) :
    wickEightPairRelabel p u (wickEightReplicaIndex i b) = wickEightReplicaIndex (p i) (u i b) := by
  rw [← finProdFinEquiv_pair, ← finProdFinEquiv_pair]
  simp only [wickEightPairRelabel, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem wickEightPairRelabel_one : wickEightPairRelabel 1 (fun _ ↦ 1) = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective x
  rw [finProdFinEquiv_pair, wickEightPairRelabel_apply]
  rfl

theorem wickEightPairRelabel_mul (p q : Equiv.Perm (Fin 4))
    (u v : Fin 4 → Equiv.Perm (Fin 2)) :
    wickEightPairRelabel p u * wickEightPairRelabel q v =
      wickEightPairRelabel (p * q) (fun i ↦ u (q i) * v i) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective x
  simp only [finProdFinEquiv_pair, Equiv.Perm.mul_apply, wickEightPairRelabel_apply]

theorem wickEightPairRelabel_inv (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2)) :
    wickEightPairRelabel p.symm (fun j ↦ (u (p.symm j)).symm) = (wickEightPairRelabel p u)⁻¹ := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j, b⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective x
  rw [finProdFinEquiv_pair]
  apply (wickEightPairRelabel p u).injective
  rw [wickEightPairRelabel_apply, wickEightPairRelabel_apply]
  simp

theorem wickSpinLength_conj {J : Type*} [Fintype J] [DecidableEq J] (h s : Equiv.Perm J) :
    wickSpinLength (MulAut.conj h s) = wickSpinLength s := by
  simp only [MulAut.conj_apply, wickSpinLength, Equiv.Perm.card_support_conj, Equiv.Perm.cycleType_conj]

theorem wickSpinDistance_conj {J : Type*} [Fintype J] [DecidableEq J] (h s t : Equiv.Perm J) :
    wickSpinDistance (MulAut.conj h s) (MulAut.conj h t) = wickSpinDistance s t := by
  simp only [wickSpinDistance, ← map_inv, ← map_mul, wickSpinLength_conj]

private theorem wickEightSpinStates_conj_forward (p : Equiv.Perm (Fin 4))
    (u : Fin 4 → Equiv.Perm (Fin 2)) {s : WickEightSpin} (hs : s ∈ wickEightSpinStates) :
    MulAut.conj (wickEightPairRelabel p u) s ∈ wickEightSpinStates := by
  have hs' := (Finset.mem_filter.mp hs).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
  let i := p.symm j
  have h (b : Fin 2) (hb : wickEightReplicaIndex i b ∈ s.support) :
      wickEightReplicaIndex j (u i b) ∈ (MulAut.conj (wickEightPairRelabel p u) s).support := by
    rw [MulAut.conj_apply, Equiv.Perm.support_conj]
    exact Finset.mem_map.mpr ⟨_, hb, by simp [wickEightPairRelabel_apply, i]⟩
  obtain ⟨b, hb⟩ : ∃ b, wickEightReplicaIndex i b ∈ s.support := (hs' i).elim (fun h₀ ↦ ⟨0, h₀⟩)
    (fun h₁ ↦ ⟨1, h₁⟩)
  have hm := h b hb
  generalize u i b = k at hm
  fin_cases k
  · exact Or.inl hm
  · exact Or.inr hm

/-- Pair relabelings preserve precisely the no-fixed-pair condition. -/
theorem wickEightSpinStates_conj_iff (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
    (s : WickEightSpin) : MulAut.conj (wickEightPairRelabel p u) s ∈ wickEightSpinStates ↔ s ∈ wickEightSpinStates := by
  refine ⟨fun hs ↦ ?_, wickEightSpinStates_conj_forward p u⟩
  have h := wickEightSpinStates_conj_forward p.symm (fun j ↦ (u (p.symm j)).symm) hs
  rw [wickEightPairRelabel_inv, MulAut.conj_apply, MulAut.conj_apply, inv_inv, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel, one_mul] at h
  rwa [mul_assoc, inv_mul_cancel, mul_one] at h

/-- A pair-invariant gauge gives identical rows throughout each orbit. -/
theorem wickEightGaugeRow_conj (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
    (d : ℝ) (f : WickEightSpin → ℝ) (i : ℕ) (s : WickEightSpin)
    (hf : ∀ t ∈ wickEightSpinStates, f (MulAut.conj (wickEightPairRelabel p u) t) = f t) :
    wickEightGaugeRow d f i (MulAut.conj (wickEightPairRelabel p u) s) = wickEightGaugeRow d f i s := by
  symm
  unfold wickEightGaugeRow
  refine Finset.sum_bij (fun t _ ↦ MulAut.conj (wickEightPairRelabel p u) t)
    (fun t ht ↦ (wickEightSpinStates_conj_iff p u t).mpr ht) ?_ ?_ ?_
  · intro x _ y _ h
    exact (MulAut.conj (wickEightPairRelabel p u)).injective h
  · intro y hy
    obtain ⟨t, rfl⟩ := (MulAut.conj (wickEightPairRelabel p u)).surjective y
    exact ⟨t, (wickEightSpinStates_conj_iff p u t).mp hy, rfl⟩
  · intro t ht
    simp only [wickEightExtractedWeight, wickSpinLength_conj, wickSpinEdgeWeight,
      wickSpinDistance_conj, hf t ht]

/-- Certified rows on orbit representatives suffice for all allowed spins. -/
theorem wickEightGaugeRows_of_representatives (d : ℝ) (f : WickEightSpin → ℝ) (i : ℕ) (c : ℝ)
    (R : Finset WickEightSpin) (hR : R ⊆ wickEightSpinStates)
    (hcover : ∀ s ∈ wickEightSpinStates, ∃ t ∈ R, ∃ (p : Equiv.Perm (Fin 4))
      (u : Fin 4 → Equiv.Perm (Fin 2)), s = MulAut.conj (wickEightPairRelabel p u) t)
    (hinv : ∀ (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2)),
      ∀ t ∈ wickEightSpinStates, f (MulAut.conj (wickEightPairRelabel p u) t) = f t)
    (hrow : ∀ s ∈ R, wickEightGaugeRow d f i s ≤ c * f s ^ i) :
    ∀ s ∈ wickEightSpinStates, wickEightGaugeRow d f i s ≤ c * f s ^ i := by
  intro s hs
  obtain ⟨t, ht, p, u, rfl⟩ := hcover s hs
  rw [wickEightGaugeRow_conj p u d f i t (hinv p u), hinv p u t (hR ht)]
  exact hrow t ht

end PEPSProofs.ReadoutBorn
