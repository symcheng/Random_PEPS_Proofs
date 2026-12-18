import PEPSProofs.AmplitudeFinitePowersMeshCount
import PEPSProofs.AmplitudeFinitePowersSextic

/-! Peel only grid sites. After the first deletion all remaining steps have a paired exterior neighbor. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S : Finset (TorusVertex L L)} {o v w : TorusVertex L L} {k m : ℕ}

omit [NeZero L] [Fact (1 < L)] in
theorem mesh_axis (o : TV) (k : ℕ) (i j : ℕ) (hi : i < L) (hj : j < L) :
    onMesh o k (o.1 + i, o.2 + j) ↔ i % k = 0 ∨ j % k = 0 := by
  simp [onMesh, loc, rankFrom, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj]

theorem mesh_reach {P : TV → Prop} (ho : P o)
    (hs : ∀ x y, P x → (TG).Adj x y → onMesh o k y → P y) (hv : onMesh o k v) : P v := by
  let z := fun i j : ℕ ↦ ((o.1 + i, o.2 + j) : TV)
  have hrow (i j : ℕ) (hi : i < L) (hj : j < L) (hm : j % k = 0)
      (hz : P (z 0 j)) : P (z i j) := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      refine hs _ _ (ih (by omega)) ?_ ((mesh_axis _ _ _ _ hi hj).mpr (.inr hm))
      simpa only [z, Nat.cast_succ, ← add_assoc] using torusGraph_adj_right
        (o.1 + (i : ZMod L)) (o.2 + (j : ZMod L))
  have hcol (i j : ℕ) (hi : i < L) (hj : j < L) (hm : i % k = 0)
      (hz : P (z i 0)) : P (z i j) := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      refine hs _ _ (ih (by omega)) ?_ ((mesh_axis _ _ _ _ hi hj).mpr (.inl hm))
      simpa only [z, Nat.cast_succ, ← add_assoc] using torusGraph_adj_up
        (o.1 + (i : ZMod L)) (o.2 + (j : ZMod L))
  have he : z (loc o v).1 (loc o v).2 = v := by simp [z, loc, rankFrom]
  have hi : (loc o v).1 < L := ZMod.val_lt _
  have hj : (loc o v).2 < L := ZMod.val_lt _
  have h0 : P (z 0 0) := by simpa [z] using ho
  rw [← he]
  rcases hv with h | h
  · exact hcol _ _ hi hj h (hrow _ _ hi (NeZero.pos _) (Nat.zero_mod _) h0)
  · exact hrow _ _ hi hj h (hcol _ _ (NeZero.pos _) hj (Nat.zero_mod _) h0)

theorem mesh_front (ho : o ∉ S) (hp : ∃ w ∉ S, (TG).Adj o w)
    (hx : (S \ retained o k S).Nonempty) :
    ∃ v ∈ S, onMesh o k v ∧ ∃ w ∉ S, (TG).Adj v w ∧ ∃ y ∉ S, (TG).Adj w y := by
  let P := fun x ↦ x ∉ S ∧ ∃ w ∉ S, (TG).Adj x w
  obtain ⟨v, hv⟩ := hx
  obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hv
  have hm : onMesh o k v := by
    by_contra hn
    exact hb (Finset.mem_filter.mpr ⟨ha, hn⟩)
  by_contra hn
  refine (mesh_reach (P := P) ⟨ho, hp⟩ ?_ hm).1 ha
  intro x y hxy h hy
  exact ⟨fun h' ↦ hn ⟨y, h', hy, x, hxy.1, h.symm, hxy.2⟩, x, hxy.1, h.symm⟩

omit [Fact (1 < L)] [NeZero L] in
theorem retain_erase (hm : onMesh o k v) (S : Finset TV) :
    retained o k (S.erase v) = retained o k S := by
  ext x
  simp only [retained, Finset.mem_filter, Finset.mem_erase]
  by_cases h : x = v
  · simp [h, hm]
  · simp [h]

variable [Fact (2 < L)] {D : ℕ} [NeZero D]

def second (S : Finset TV) (D : ℕ) := ∫ x, unitZ S x ^ 2 ∂Domain.law L D

omit [Fact (2 < L)] in
theorem second_mono {A : Finset TV} (ha : A ⊆ S) :
    second A D ≤ second S D := by
  unfold second
  rw [unit_parseval, unit_parseval]
  exact weightSum_mono (Finset.powerset_mono.mpr ha)

theorem second_step (hv : v ∈ S) {b : ℝ}
    (hj : energy TG D (joined TG S v) ≤ b * energy TG D S.powerset) :
    second S D - second (S.erase v) D ≤ b * second S D := by
  have hi := insert_energy TG D (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, torus_degree_four] at hi
  have he := hi.trans (add_le_add le_rfl hj)
  rw [unit_energy, unit_energy, ← Finset.card_erase_add_one hv, pow_succ'] at he
  unfold second
  apply le_of_mul_le_mul_left _ (mul_pos (singletonFactor_pos D)
    (pow_pos (singletonFactor_pos D) (S.erase v).card))
  change singletonFactor D * _ * _ ≤ singletonFactor D * _ + _ at he
  linarith only [he]

theorem paired_mesh_loss (hL : 7 ≤ L) (hq : (D : ℝ)⁻¹ ≤ 1 / 2)
    (ho : o ∉ S) (hp : ∃ w ∉ S, (TG).Adj o w) (k : ℕ) :
    second S D - second (retained o k S) D ≤
      (S \ retained o k S).card * (markConstant * (D : ℝ)⁻¹ ^ 6) * second S D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases (S \ retained o k S).eq_empty_or_nonempty with he | hx
    · have hs : retained o k S = S := Finset.Subset.antisymm (Finset.filter_subset _ _)
        (Finset.sdiff_eq_empty_iff_subset.mp he)
      simp [hs]
    obtain ⟨v, hv, hm, w, hw, ha, y, hy, hb⟩ := mesh_front ho hp hx
    have h₁ := second_step hv (joined_fine hq hL ha hw hb hy)
    have hsub := Finset.erase_subset v S
    have h₂ := ih _ (Finset.erase_ssubset hv) (fun h ↦ ho (hsub h))
      (hp.imp fun _ h ↦ ⟨fun hn ↦ h.1 (hsub hn), h.2⟩)
    rw [retain_erase hm] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (second_mono hsub)
      (by unfold markConstant; positivity))
    have he : (S \ retained o k S).card = (S.erase v \ retained o k S).card + 1 := by
      have ht : v ∈ S \ retained o k S := Finset.mem_sdiff.mpr ⟨hv,
        fun h ↦ (Finset.mem_filter.mp h).2 hm⟩
      rw [← Finset.card_erase_add_one ht, Finset.erase_sdiff_comm]
    rw [he, Nat.cast_add, Nat.cast_one]
    linarith only [h₁, h₃]

theorem mesh_loss (hL : 7 ≤ L) (hq : (D : ℝ)⁻¹ ≤ 1 / 2) (ho : o ∉ S) (k : ℕ) :
    second S D - second (retained o k S) D ≤
      (markConstant * (D : ℝ)⁻¹ ^ 4 +
        (S \ retained o k S).card * (markConstant * (D : ℝ)⁻¹ ^ 6)) * second S D := by
  let v := (o.1 + 1, o.2)
  have ha : (TG).Adj o v := torusGraph_adj_right _ _
  have hm : onMesh o k v := Or.inr (by simp [loc, rankFrom, v])
  let U := S.erase v
  have hs : U ⊆ S := Finset.erase_subset _ _
  have he : retained o k U = retained o k S := retain_erase hm _
  have h := paired_mesh_loss (o := o) (S := U) hL hq (fun hu ↦ ho (hs hu))
    ⟨v, Finset.notMem_erase _ _, ha⟩ k
  rw [he] at h
  have hz : 0 ≤ second U D := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl (retained o k S)))
  have hl : 0 < markConstant := by unfold markConstant; positivity
  have hf := second_mono (D := D) hs
  rw [add_mul]
  refine le_trans (le_of_eq (show _ = (second S D - second U D) +
      (second U D - second (retained o k S) D) by ring)) (add_le_add ?_ (h.trans ?_))
  · by_cases hv : v ∈ S
    · exact second_step hv (joined_coarse hq hL ha.symm ho)
    · rw [show U = S from Finset.erase_eq_of_notMem hv, sub_self]
      exact mul_nonneg (by positivity) (hz.trans hf)
  · gcongr

end PEPSProofs.AmplitudeFinitePowers
