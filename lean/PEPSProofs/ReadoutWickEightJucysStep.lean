import PEPSProofs.ReadoutWickEdge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! Jucys–Murphy factors of the Cayley-distance convolution. -/

open Equiv Equiv.Perm

namespace PEPSProofs.ReadoutBorn

private theorem wickLength_disjoint_mul {J : Type*} [Fintype J] [DecidableEq J]
    {f g : Equiv.Perm J} (hd : Equiv.Perm.Disjoint f g) :
    wickSpinLength (f * g) = wickSpinLength f + wickSpinLength g := by
  have hf := twice_wickCycleCount_le_support f
  have hg := twice_wickCycleCount_le_support g
  unfold wickSpinLength
  rw [hd.card_support_mul, hd.cycleType_mul, Multiset.card_add]
  omega

/-- Deleting a moved label from its cycle reduces the Cayley length by one. -/
theorem wickLength_remove_label {J : Type*} [Fintype J] [DecidableEq J]
    (f : Equiv.Perm J) (x : J) (hx : f x ≠ x) :
    wickSpinLength (Equiv.swap x (f x) * f) + 1 = wickSpinLength f := by
  classical
  let c := f.cycleOf x
  let d := f * c⁻¹
  let t := Equiv.swap x (f x)
  have hc_mem : c ∈ f.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)
  have hc := (mem_cycleFactorsFinset_iff.mp hc_mem).1
  have hcx : c x = f x := cycleOf_apply_self f x
  have hxc : c x ≠ x := by rw [hcx]; exact hx
  have hcd : Equiv.Perm.Disjoint c d := (disjoint_mul_inv_of_mem_cycleFactorsFinset hc_mem).symm
  have hfactor : c * d = f := hcd.commute.eq.trans (by simp [d])
  have ht : t = Equiv.swap x (c x) := by simp [t, hcx]
  have hsub : (t * c).support ⊆ c.support := by
    rw [ht]
    exact fun y hy ↦ (mem_support_swap_mul_imp_mem_support_ne hy).1
  have htd := hcd.mono hsub (show d.support ≤ d.support from le_rfl)
  have hcycleStep : wickSpinLength (t * c) + 1 = wickSpinLength c := by
    by_cases htwo : c (c x) = x
    · have hs := hc.eq_swap_of_apply_apply_eq_self hxc htwo
      have hid : t * c = 1 := by rw [ht, ← hs, hs]; simp
      have hsupp : c.support.card = 2 := by rw [hs]; exact card_support_swap hxc.symm
      unfold wickSpinLength
      rw [hid, hc.cycleType, hsupp]
      simp
    · have hnew := hc.swap_mul hxc htwo
      rw [ht]
      unfold wickSpinLength
      rw [hnew.cycleType, hc.cycleType]
      simp only [Multiset.card_singleton]
      rw [support_swap_mul_eq c x htwo, Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem (mem_support.mpr hxc)]
      have hcard := c.two_le_card_support_of_ne_one (by
        intro he
        exact hxc (by rw [he]; rfl))
      omega
  change wickSpinLength (t * f) + 1 = wickSpinLength f
  rw [← hfactor, ← mul_assoc, wickLength_disjoint_mul htd, wickLength_disjoint_mul hcd]
  omega


private noncomputable def wickLift {n : ℕ} (f : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  f.extendDomain (finSuccAboveEquiv 0)

private theorem wickLift_zero {n : ℕ} (f : Equiv.Perm (Fin n)) : wickLift f 0 = 0 :=
  extendDomain_apply_not_subtype _ _ (by simp)

private theorem wickLift_succ {n : ℕ} (f : Equiv.Perm (Fin n)) (j : Fin n) :
    wickLift f j.succ = (f j).succ := by
  simpa only [wickLift, finSuccAboveEquiv_apply, Fin.succAbove_zero] using
    f.extendDomain_apply_image (finSuccAboveEquiv 0) j

private theorem wickLift_length {n : ℕ} (f : Equiv.Perm (Fin n)) :
    wickSpinLength (wickLift f) = wickSpinLength f := by
  rw [wickLift, wickSpinLength, wickSpinLength, card_support_extend_domain, cycleType_extendDomain]

private theorem wickDecomposeFin_swap {n : ℕ} (p : Fin (n + 1)) (f : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p,f) = Equiv.swap 0 p * wickLift f := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [wickLift_zero]
  · simp [wickLift_succ]

/-- Reinserting the distinguished label increases length precisely in a nontrivial swap. -/
theorem wickDecomposeFin_length {n : ℕ} (p : Fin (n + 1)) (f : Equiv.Perm (Fin n)) :
    wickSpinLength (Equiv.Perm.decomposeFin.symm (p,f)) =
      wickSpinLength f + if p = 0 then 0 else 1 := by
  by_cases hp : p = 0
  · subst p
    rw [wickDecomposeFin_swap, swap_self, ← Equiv.Perm.one_def, one_mul, wickLift_length, ite_eq_left rfl, add_zero]
  · let g := Equiv.Perm.decomposeFin.symm (p,f)
    have hzero : g 0 = p := Equiv.Perm.decomposeFin_symm_apply_zero p f
    have hstep := wickLength_remove_label g 0 (by simpa only [hzero] using hp)
    have hremove : Equiv.swap 0 (g 0) * g = wickLift f := by
      rw [hzero]
      change Equiv.swap 0 p * Equiv.Perm.decomposeFin.symm (p,f) = _
      rw [wickDecomposeFin_swap, ← mul_assoc]
      simp
    simpa only [g, hremove, wickLift_length, ite_eq_right hp] using hstep.symm

open scoped BigOperators

/-- One Jucys–Murphy factor, as an identity of natural-weighted convolutions. -/
theorem wickJucys_convolution_step {n : ℕ} (hn : 0 < n) (q : ℕ)
    (s : Equiv.Perm (Fin (n + 1))) (w : Equiv.Perm (Fin (n + 1)) → ℕ) :
    (∑ p : Equiv.Perm (Fin (n + 1)), q ^ (n - wickSpinLength p) * w (s * p)) =
      ∑ f : Equiv.Perm (Fin n), q ^ (n - 1 - wickSpinLength f) *
        (q * w (s * wickLift f) + ∑ j : Fin n, w (s * (Equiv.swap 0 j.succ * wickLift f))) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hf : wickSpinLength f ≤ n - 1 := by
    by_cases h : f = 1
    · simp [h, wickSpinLength]
    have hcy := Equiv.Perm.card_cycleType_pos.mpr h
    have hs : f.support.card ≤ n := by simpa using Finset.card_le_univ f.support
    unfold wickSpinLength
    omega
  rw [Fin.sum_univ_succ]
  simp_rw [wickDecomposeFin_length, wickDecomposeFin_swap]
  simp only [Fin.succ_ne_zero, ite_false, ite_true, add_zero, swap_self, ← Equiv.Perm.one_def, one_mul]
  have he0 : n - wickSpinLength f = (n - 1 - wickSpinLength f) + 1 := by omega
  have he1 : n - (wickSpinLength f + 1) = n - 1 - wickSpinLength f := by omega
  simp_rw [he0, he1, pow_succ, ← Finset.mul_sum, mul_add, mul_assoc]

private theorem wickViaEmbedding_mul {I J : Type*}
    (e : I ↪ J) (u v : Equiv.Perm I) :
    (u * v).viaEmbedding e = u.viaEmbedding e * v.viaEmbedding e := by
  simp only [← viaEmbeddingHom_apply, map_mul]

private theorem wickViaEmbedding_swap {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ↪ J) (a b : I) : (Equiv.swap a b).viaEmbedding e = Equiv.swap (e a) (e b) := by
  classical
  apply Equiv.ext
  intro y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [viaEmbedding_apply]
    by_cases hxa : x = a
    · subst x; simp
    by_cases hxb : x = b
    · subst x; simp
    rw [swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne (e.injective.ne hxa) (e.injective.ne hxb)]
  · rw [viaEmbedding_apply_of_notMem _ _ _ hy]
    exact (swap_apply_of_ne_of_ne (fun h ↦ hy ⟨a,h.symm⟩) (fun h ↦ hy ⟨b,h.symm⟩)).symm

private theorem wickLift_viaEmbedding {J : Type*} {n : ℕ} (e : Fin (n + 1) ↪ J)
    (f : Equiv.Perm (Fin n)) :
    (wickLift f).viaEmbedding e = f.viaEmbedding ((Fin.succEmb n).trans e) := by
  classical
  let ζ := (Fin.succEmb n).trans e
  apply Equiv.ext
  intro y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    refine Fin.cases ?_ (fun j ↦ ?_) x
    · rw [viaEmbedding_apply, wickLift_zero, viaEmbedding_apply_of_notMem]
      rintro ⟨j, hj⟩
      exact Fin.succ_ne_zero j (e.injective hj)
    · rw [viaEmbedding_apply, wickLift_succ]
      exact (f.viaEmbedding_apply ζ j).symm
  · have hz : y ∉ Set.range ζ := fun ⟨j,hj⟩ ↦ hy ⟨j.succ,hj⟩
    rw [viaEmbedding_apply_of_notMem _ _ _ hy, viaEmbedding_apply_of_notMem _ _ _ hz]

/-- Cayley-weighted convolution over the permutations of a set of ambient labels. -/
noncomputable def wickJucysConvolution {J : Type*} {n : ℕ} (labels : Fin n ↪ J)
    (q : ℕ) (w : Equiv.Perm J → ℕ) (s : Equiv.Perm J) : ℕ :=
  ∑ f : Equiv.Perm (Fin n), q ^ (n - 1 - wickSpinLength f) * w (s * f.viaEmbedding labels)

/-- The single-factor step can be iterated on one ambient row vector. -/
theorem wickJucysConvolution_succ {J : Type*} [DecidableEq J] {n : ℕ} (hn : 0 < n)
    (labels : Fin (n + 1) ↪ J) (q : ℕ) (w : Equiv.Perm J → ℕ) (s : Equiv.Perm J) :
    let rest := (Fin.succEmb n).trans labels
    wickJucysConvolution labels q w s =
      q * wickJucysConvolution rest q w s +
        ∑ j : Fin n, wickJucysConvolution rest q w (s * Equiv.swap (labels 0) (labels j.succ)) := by
  dsimp only
  unfold wickJucysConvolution
  let g : Equiv.Perm (Fin (n + 1)) → ℕ := fun p ↦ w (s * p.viaEmbedding labels)
  have h := wickJucys_convolution_step hn q (1 : Equiv.Perm (Fin (n + 1))) g
  simp only [one_mul, g, wickLift_viaEmbedding, wickViaEmbedding_mul, wickViaEmbedding_swap, ← mul_assoc] at h
  rw [Nat.add_sub_cancel, h]
  simp_rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  · exact Finset.sum_comm

private theorem wickViaEmbedding_one {I J : Type*} (e : I ↪ J) :
    (1 : Equiv.Perm I).viaEmbedding e = 1 := by
  rw [← viaEmbeddingHom_apply, map_one]

/-- The final one-label convolution is the original vector entry. -/
theorem wickJucysConvolution_one {J : Type*} (labels : Fin 1 ↪ J)
    (q : ℕ) (w : Equiv.Perm J → ℕ) (s : Equiv.Perm J) :
    wickJucysConvolution labels q w s = w s := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  unfold wickJucysConvolution
  rw [hu, Finset.sum_singleton]
  simp [wickViaEmbedding_one]

/-- For all eight labels the convolution is the Wick-distance row sum. -/
theorem wickJucysConvolution_eight (q : ℕ) (w : Equiv.Perm (Fin 8) → ℕ) (s : Equiv.Perm (Fin 8)) :
    wickJucysConvolution (Function.Embedding.refl (Fin 8)) q w s =
      ∑ t : Equiv.Perm (Fin 8), q ^ (7 - wickSpinDistance s t) * w t := by
  unfold wickJucysConvolution
  have he (f : Equiv.Perm (Fin 8)) : f.viaEmbedding (Function.Embedding.refl (Fin 8)) = f := by
    apply Equiv.ext
    intro i
    exact f.viaEmbedding_apply (Function.Embedding.refl _) i
  simp only [he]
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ ?_
  intro f
  simp [wickSpinDistance, ← mul_assoc]

end PEPSProofs.ReadoutBorn
