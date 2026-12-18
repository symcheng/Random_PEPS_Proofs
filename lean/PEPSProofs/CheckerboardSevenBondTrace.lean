import PEPSProofs.CheckerboardSevenBondNormalization

/-! Eliminate matched row indices on the left and the right of a bond.
A pair of slots is free precisely when its index belongs to the chosen subset. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
variable {D : ℕ} [NeZero D] {J : Type*} [Fintype J] [DecidableEq J]

omit [NeZero D] in
theorem match_eliminate (x : Equiv.Perm J) (f : (J → Pair D) → ℂ) :
    ∑ q, f q * spinMatch q x = ∑ a : J → Fin D, f (fun j ↦ (a (x j), a j)) := by
  let E := Equiv.arrowProdEquivProdArrow J (fun _ ↦ Fin D) (fun _ ↦ Fin D)
  rw [← E.symm.sum_comp (fun q ↦ f q * spinMatch q x), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (∑ b : J → Fin D, f (fun j ↦ (b j, a j)) * wickMatchingWeight b a x) = _
  simp only [wickMatchingWeight_eq_ite, ← funext_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem left_trace (i : J → Fin (D ^ 2)) (x : Equiv.Perm J) :
    leftSpin i x = ∑ a : J → Fin D, ∏ j, bondKernel (i j) (a (x j), a j) := by
  exact match_eliminate x (fun q ↦ ∏ j, bondKernel (i j) (q j))

theorem right_trace (i : J → Fin (D ^ 2)) (y : Equiv.Perm J) :
    rightSpin i y = ∑ d : J → Fin D, ∏ j, bondKernel (i j) (d j, d (y.symm j)).swap := by
  rw [rightSpin, match_eliminate y (fun q ↦ ∏ j, bondKernel (i j) (q j).swap)]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr y (Equiv.refl (Fin D))) _ _ fun d ↦ ?_
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]

def pairOf (j : Fin 8) : Fin 4 := ⟨j.val / 2, by omega⟩

theorem pairOf_index (k : Fin 4) (j : Fin 2) :
    pairOf (wickEightReplicaIndex k j) = k := by
  apply Fin.ext
  change (2 * k.val + j.val) / 2 = k.val
  omega

def allowed {K : ℕ} [NeZero K] (P : Pattern) (i : Fin 8 → Fin K) :=
  ∀ j, pairOf j ∉ P → i j = 0

theorem allowed_packed {K : ℕ} [NeZero K] (P : Pattern) (b : Block K) :
    allowed P (packed b) ↔ flags b ⊆ P := by
  constructor
  · intro ho k hk
    by_contra hn
    have hz (j : Fin 2) := ho (wickEightReplicaIndex k j) (by rwa [pairOf_index])
    apply (Finset.mem_filter.mp hk).2
    apply Prod.ext
    · simpa only [packed_slot, ite_true] using hz 0
    simpa only [packed_slot, Fin.isValue, Fin.reduceEq, ite_false] using hz 1
  intro hs j hj
  have he : b (pairOf j) = (0, 0) :=
    Classical.byContradiction fun hn ↦ hj (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have hi : wickEightReplicaIndex (pairOf j) ⟨j.val % 2, by omega⟩ = j := by
    apply Fin.ext
    change 2 * (j.val / 2) + j.val % 2 = j.val
    omega
  conv_lhs => rw [← hi, packed_slot, he]
  simp

theorem free_allowed (x y : WickEightSpin) (P : Pattern) :
    freePairs D x y P =
      ∑ i : Fin 8 → Fin (D ^ 2) with allowed P i, edgeSpin i x y := by
  rw [freePairs, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.ofBijective packed (packed_bijective _)) _ _ fun b ↦ ?_
  exact if_congr (allowed_packed P b).symm rfl rfl

def slotWeight (D : ℕ) (P : Pattern) (j : Fin 8) : ℂ :=
  if pairOf j ∈ P then (D : ℂ)⁻¹ else (D : ℂ)⁻¹ * (D : ℂ)⁻¹

def linked (P : Pattern) (j : Fin 8) (q t : Pair D) : Prop :=
  if pairOf j ∈ P then t = q else q.1 = q.2 ∧ t.1 = t.2

theorem pair_entry (P : Pattern) (j : Fin 8) (q t : Pair D) :
    (∑ i : Fin (D ^ 2), if pairOf j ∉ P → i = 0 then
      bondKernel i q * bondKernel i t.swap else 0) =
      if linked P j q t then slotWeight D P j else 0 := by
  by_cases hj : pairOf j ∈ P
  · simp only [hj, not_true_eq_false, false_implies, ite_true, kernel_pair, Matrix.one_apply,
      linked, slotWeight, mul_ite, mul_one, mul_zero]
  simp only [hj, not_false_eq_true, true_implies, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, linked, slotWeight, ite_false, (kernel_zero t).2, (kernel_zero q).1,
    (kernel_zero t).1, wickDelta]
  by_cases hq : q.1 = q.2 <;> by_cases ht : t.1 = t.2 <;> simp [hq, ht, eq_comm]

def scale (D : ℕ) (P : Pattern) := ∏ j, slotWeight D P j

theorem partial_resolution (P : Pattern) (q t : Fin 8 → Pair D) :
    (∑ i : Fin 8 → Fin (D ^ 2) with allowed P i, ∏ j, bondKernel (i j) (q j) *
      bondKernel (i j) (t j).swap) =
      if ∀ j, linked P j (q j) (t j) then scale D P else 0 := by
  let f (j : Fin 8) (a : Fin (D ^ 2)) := if pairOf j ∉ P → a = 0 then
    bondKernel a (q j) * bondKernel a (t j).swap else 0
  calc
    _ = ∑ i : Fin 8 → Fin (D ^ 2), ∏ j, f j (i j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold f
      rw [Fintype.prod_ite_zero]
      unfold allowed
      split <;> rfl
    _ = ∏ j, ∑ a, f j a := (Fintype.prod_sum f).symm
    _ = _ := by
      unfold f scale
      simp_rw [pair_entry, Fintype.prod_ite_zero]
      split <;> rfl

theorem free_trace (x y : WickEightSpin) (P : Pattern) :
    freePairs D x y P = ∑ a : Fin 8 → Fin D, ∑ d : Fin 8 → Fin D,
      if ∀ j, linked P j (a (x j), a j) (d j, d (y.symm j)) then scale D P else 0 := by
  rw [free_allowed]
  simp only [edgeSpin, left_trace, right_trace, Finset.sum_mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦
    partial_resolution P (fun j ↦ (a (x j), a j)) (fun j ↦ (d j, d (y.symm j)))

end PEPSProofs.ReadoutBorn.CheckerboardSeven
