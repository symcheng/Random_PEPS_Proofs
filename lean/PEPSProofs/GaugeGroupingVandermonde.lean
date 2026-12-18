import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Disjoint interpolation spaces for the three-wire separator. -/

open scoped BigOperators InnerProductSpace

namespace PEPSProofs.GaugeGrouping

/-- The column of a Vandermonde matrix associated with one node. -/
def interpolationColumn (d : ℕ) (t : ℂ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ t ^ i.val)

/-- Any at most `d` distinct interpolation columns are linearly independent. -/
theorem interpolationColumn_linearIndependent {d : ℕ} {J : Type*} [Fintype J]
    (hd : Fintype.card J ≤ d) {t : J → ℂ} (ht : Function.Injective t) :
    LinearIndependent ℂ (fun j ↦ interpolationColumn d (t j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h j
  let e := Fintype.equivFin J
  let r : Fin (Fintype.card J) → ℂ := t ∘ e.symm
  let v : Fin (Fintype.card J) → ℂ := c ∘ e.symm
  have hs (i : Fin (Fintype.card J)) : (∑ k, v k * r k ^ i.val) = 0 := by
    rw [show (∑ k, v k * r k ^ i.val) = ∑ k, c k * t k ^ i.val from
      Equiv.sum_comp e.symm (fun k ↦ c k * t k ^ i.val)]
    have hi := congrArg (fun x : EuclideanSpace ℂ (Fin d) ↦ x.ofLp (Fin.castLE hd i)) h
    simpa [interpolationColumn, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] using hi
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := v) (ht.comp e.symm.injective) hs
  simpa [v] using congrFun hv (e j)

/-- Each label has its own disjoint block of interpolation nodes. -/
def interpolationNode {J : Type*} (m : ℕ) (code : J → ℕ) (jk : J × Fin m) : ℂ :=
  ((m * code jk.1 + jk.2.val : ℕ) : ℂ)

theorem interpolationNode_injective {J : Type*} {m : ℕ} {code : J → ℕ}
    (hcode : Function.Injective code) : Function.Injective (interpolationNode m code) := by
  intro x y h
  have hnat : m * code x.1 + x.2.val = m * code y.1 + y.2.val := by
    change ((m * code x.1 + x.2.val : ℕ) : ℂ) = ((m * code y.1 + y.2.val : ℕ) : ℂ) at h
    exact_mod_cast h
  have hm : 0 < m := Nat.zero_lt_of_lt x.2.isLt
  have hdiv := congrArg (fun n ↦ n / m) hnat
  simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt x.2.isLt, Nat.div_eq_of_lt y.2.isLt, add_zero] at hdiv
  have hmod := congrArg (fun n ↦ n % m) hnat
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt, Nat.mod_eq_of_lt y.2.isLt] at hmod
  exact Prod.ext (hcode hdiv) (Fin.ext hmod)


/-- The first-wire subspace at one Bell label. -/
def interpolationSpace {J : Type*} (d m : ℕ) (code : J → ℕ) (j : J) :
    Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
  Submodule.span ℂ (Set.range fun k : Fin m ↦ interpolationColumn d (interpolationNode m code (j, k)))

theorem interpolationSpace_finrank {J : Type*} {d m : ℕ} (hd : m ≤ d) {code : J → ℕ}
    (hcode : Function.Injective code) (j : J) :
    Module.finrank ℂ (interpolationSpace d m code j) = m := by
  have hli := interpolationColumn_linearIndependent
    (show Fintype.card (Fin m) ≤ d by simpa using hd)
    (t := fun k ↦ interpolationNode m code (j, k)) (fun u v huv ↦
      congrArg Prod.snd (interpolationNode_injective hcode huv))
  rw [interpolationSpace, finrank_span_eq_card hli, Fintype.card_fin]

theorem interpolationSpace_disjoint {J : Type*} {d m : ℕ} (hd : m + m ≤ d) {code : J → ℕ}
    (hcode : Function.Injective code) {j l : J} (hjl : j ≠ l) :
    Disjoint (interpolationSpace d m code j) (interpolationSpace d m code l) := by
  let a : Fin m ⊕ Fin m → J × Fin m := Sum.elim (fun k ↦ (j,k)) (fun k ↦ (l,k))
  have hA : Function.Injective a := by
    rintro (x | x) (y | y) h <;> simp [a, hjl, Ne.symm hjl] at h ⊢ <;> exact h
  let v := fun k ↦ interpolationColumn d (interpolationNode m code (a k))
  have hl : LinearIndependent ℂ v := interpolationColumn_linearIndependent
    (by simpa using hd) ((interpolationNode_injective hcode).comp hA)
  have hDis : Disjoint (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin m))
      (Set.range (Sum.inr : Fin m → Fin m ⊕ Fin m)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
    cases hk
  simpa [interpolationSpace, ← Set.range_comp, Function.comp_def, v, a] using hl.disjoint_span_image hDis

/-- The spans at sufficiently many labels together fill the first wire. -/
theorem iSup_interpolationSpace_eq_top {J : Type*} {d m : ℕ} {code : J → ℕ}
    (hcode : Function.Injective code) (s : Finset J) (hd : d ≤ s.card * m) :
    (⨆ j : s, interpolationSpace d m code j.val) = ⊤ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := s × Fin m) (by simpa using hd)
  let a (i : Fin d) : J × Fin m := ((e i).1.val, (e i).2)
  have ha : Function.Injective a := by
    intro i j hij
    exact e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (congrArg (fun q : J × Fin m ↦ q.2) hij))
  let v i := interpolationColumn d (interpolationNode m code (a i))
  have hl : LinearIndependent ℂ v := interpolationColumn_linearIndependent (by simp)
    ((interpolationNode_injective hcode).comp ha)
  have ht := hl.span_eq_top_of_card_eq_finrank' (by simp)
  apply top_unique
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (e i).1 (Submodule.subset_span ⟨(e i).2, rfl⟩)

end PEPSProofs.GaugeGrouping
