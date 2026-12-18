import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PEPSProofs.BornSparseBallArithmetic

/-! The finite expansion at the start of the proof of `amp:thm:finitepowers`.
The induced-patch coefficients are the Boolean Möbius transform of the patch norms.
We prove their factorization, the expansion at `y = 1`, and positivity of the
correction for a supplied list of monomials, before any moment estimates. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.AmplitudeFinitePowers

variable {V : Type*}

/-- The coefficient `H_A` of the paper, computed from all induced patches of `A`. -/
def patchCoeff (z : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * z B

private theorem patchCoeff_insert [DecidableEq V] (z : Finset V → ℝ) {v : V} {A : Finset V}
    (hv : v ∉ A) :
    patchCoeff z (insert v A) =
      patchCoeff (fun B ↦ z (insert v B)) A - patchCoeff z A := by
  unfold patchCoeff
  rw [Finset.sum_powerset_insert hv, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hvB := Finset.notMem_mono (Finset.mem_powerset.mp hB) hv
    rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvB, Nat.add_sub_add_right]
  · refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hB)
    rw [Finset.card_insert_of_notMem hv, show A.card + 1 - B.card = A.card - B.card + 1 by omega,
      pow_succ]
    ring

/-- Boolean Möbius inversion, including the empty domain. -/
theorem norm_eq_sum_patchCoeff (z : Finset V → ℝ) (A : Finset V) :
    z A = ∑ B ∈ A.powerset, patchCoeff z B := by
  classical
  induction A using Finset.induction_on generalizing z with
  | empty => simp [patchCoeff]
  | @insert v A hv ih =>
    rw [Finset.sum_powerset_insert hv, ← Finset.sum_add_distrib]
    refine (ih (fun B ↦ z (insert v B))).trans (Finset.sum_congr rfl fun B hB ↦ ?_)
    rw [patchCoeff_insert z (Finset.notMem_mono (Finset.mem_powerset.mp hB) hv)]
    ring

/-- Identifying the coefficient from any expansion valid on every subpatch of `A`. -/
theorem patchCoeff_eq_of_expansion (z f : Finset V → ℝ) (A : Finset V)
    (hz : ∀ B ⊆ A, z B = ∑ T ∈ B.powerset, f T) :
    patchCoeff z A = f A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have ha : A ∈ A.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have he := (norm_eq_sum_patchCoeff z A).symm.trans (hz A (Finset.Subset.refl _))
    have hs : ∑ B ∈ A.powerset.erase A, patchCoeff z B = ∑ B ∈ A.powerset.erase A, f B := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hB
      have hsub := Finset.mem_powerset.mp hb
      exact ih B (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        (fun T ht ↦ hz T (ht.trans hsub))
    rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ f ha, hs] at he
    exact add_left_cancel he

/-- For an induced-patch expansion indexed by bond sets `F`, precisely the
terms whose endpoint set is all of `A` contribute to `H_A`. -/
theorem patchCoeff_eq_sum_exact_support [DecidableEq V] {ι : Type*}
    (z : Finset V → ℝ) (A : Finset V) (terms : Finset ι)
    (support : ι → Finset V) (Z : ι → ℝ)
    (hz : ∀ B ⊆ A, z B = ∑ F ∈ terms with support F ⊆ B, Z F) :
    patchCoeff z A = ∑ F ∈ terms with support F = A, Z F := by
  refine patchCoeff_eq_of_expansion z (fun T ↦ ∑ F ∈ terms with support F = T, Z F) A ?_
  intro B hB
  rw [hz B hB, Finset.sum_fiberwise_eq_sum_filter]
  simp only [Finset.mem_powerset]

/-- Multiplicativity of all induced norms on two disjoint pieces implies the
same multiplicativity of their inclusion-exclusion coefficients. -/
theorem patchCoeff_union [DecidableEq V] (z : Finset V → ℝ) (A B : Finset V)
    (hd : Disjoint A B)
    (hz : ∀ S ⊆ A, ∀ T ⊆ B, z (S ∪ T) = z S * z T) :
    patchCoeff z (A ∪ B) = patchCoeff z A * patchCoeff z B := by
  unfold patchCoeff
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ ↦ p.1 ∪ p.2) (fun T _ ↦ (T ∩ A, T ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro T _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have h₁ := Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1)
    have h₂ := Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2)
    simp only [Finset.union_inter_distrib_right, h₁, h₂, Finset.inter_eq_left.mpr hp.1,
      Finset.inter_eq_left.mpr hp.2, Finset.union_empty, Finset.empty_union]
  · intro T ht
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp ht)]
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hS := Finset.card_le_card hp.1
    have hT := Finset.card_le_card hp.2
    rw [hz S hp.1 T hp.2, Finset.card_union_of_disjoint hd,
      Finset.card_union_of_disjoint (hd.mono hp.1 hp.2),
      show A.card + B.card - (S.card + T.card) = A.card - S.card + (B.card - T.card) by omega,
      pow_add]
    ring

/-- Vertices of one connected component of the graph induced on `A`. -/
def componentPatch (G : SimpleGraph V) (A : Finset V)
    (C : (G.induce (A : Set V)).ConnectedComponent) : Finset V := by
  classical
  exact ((Finset.univ : Finset (A : Set V)).filter
    (fun v ↦ (G.induce (A : Set V)).connectedComponentMk v = C)).image Subtype.val

/-- For a multiplicative patch norm, the coefficient of any patch, including
the empty patch, is the product over its actual induced components. -/
theorem patchCoeff_eq_prod_components [DecidableEq V] (G : SimpleGraph V) (z : Finset V → ℝ)
    (h0 : z ∅ = 1)
    (hz : ∀ S T, Disjoint S T → (∀ v ∈ S, ∀ w ∈ T, ¬G.Adj v w) → z (S ∪ T) = z S * z T)
    (A : Finset V) :
    letI : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
    patchCoeff z A = ∏ C, patchCoeff z (componentPatch G A C) := by
  classical
  let H := G.induce (A : Set V)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let P := componentPatch G A
  have hmem (C : H.ConnectedComponent) (v : V) :
      v ∈ P C ↔ ∃ hv : v ∈ A, H.connectedComponentMk ⟨v, hv⟩ = C := by
    simp only [P, componentPatch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, hw⟩, hc, rfl⟩
      exact ⟨hw, hc⟩
    · rintro ⟨hv, hc⟩
      exact ⟨⟨v, hv⟩, hc, rfl⟩
  have hcover : Finset.univ.biUnion P = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨C, _, hvC⟩ := Finset.mem_biUnion.mp hv
      exact ((hmem C v).mp hvC).choose
    · intro hv
      exact Finset.mem_biUnion.mpr ⟨H.connectedComponentMk ⟨v, hv⟩, Finset.mem_univ _,
        (hmem _ _).mpr ⟨hv, rfl⟩⟩
  have hprod (F : Finset H.ConnectedComponent) :
      patchCoeff z (F.biUnion P) = ∏ C ∈ F, patchCoeff z (P C) := by
    induction F using Finset.induction_on with
    | empty => simp [patchCoeff, h0]
    | @insert C F hC ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert hC, ← ih]
      have hsep {x y : V} (hx : x ∈ P C) (hy : y ∈ F.biUnion P)
          (hxy : x = y ∨ G.Adj x y) : False := by
        obtain ⟨D, hD, hyD⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨hxA, hxC⟩ := (hmem C x).mp hx
        obtain ⟨hyA, hyC⟩ := (hmem D y).mp hyD
        have hCD : C = D := by
          rw [← hxC, ← hyC]
          rcases hxy with rfl | e
          · rfl
          · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              (show H.Adj ⟨x, hxA⟩ ⟨y, hyA⟩ from e)
        exact hC (hCD.symm ▸ hD)
      have hd : Disjoint (P C) (F.biUnion P) :=
        Finset.disjoint_left.mpr fun _ hx hy ↦ hsep hx hy (Or.inl rfl)
      exact patchCoeff_union z _ _ hd fun S hS T hT ↦
        hz S T (hd.mono hS hT) (fun _ hx _ hy e ↦ hsep (hS hx) (hT hy) (Or.inr e))
  exact (congrArg (patchCoeff z) hcover.symm).trans (hprod Finset.univ)

/-- A template whose induced norms all equal one has no nonempty
coefficient, so every nonconstant monomial in those coefficients vanishes. -/
theorem patchCoeff_eq_zero_of_unit (z : Finset V → ℝ) (A : Finset V)
    (hA : A.Nonempty) (hz : ∀ B ⊆ A, z B = 1) :
    patchCoeff z A = 0 := by
  classical
  have h := patchCoeff_eq_of_expansion z (fun T ↦ if T = ∅ then 1 else 0) A
    (fun B hb ↦ by simp [hz B hb])
  simpa only [ite_eq_right hA.ne_empty] using h

/-- Adding an isolated normalized site leaves every subpatch norm unchanged.
In particular, this cancels the singleton coefficient when `z {v} = z ∅`. -/
theorem patchCoeff_eq_zero_of_isolated [DecidableEq V] (z : Finset V → ℝ) (A : Finset V)
    (v : V) (hv : v ∈ A) (hiso : ∀ S ⊆ A.erase v, z (insert v S) = z S) :
    patchCoeff z A = 0 := by
  rw [← Finset.insert_erase hv, patchCoeff_insert z (Finset.notMem_erase v A), sub_eq_zero]
  unfold patchCoeff
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp only [hiso S (Finset.mem_powerset.mp hS)]

section Contraction

variable [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Remove the individual row scales from the normalized TNLean contraction.
For rows with unit singleton contractions this is simply `partialContraction`. -/
def unitPatchNorm (X : SiteRows G D p) (A : Finset V) : ℝ :=
  partialContraction X A / ∏ v ∈ A, partialContraction X {v}

/-- The graph contraction with singleton scales removed has the required
multiplicativity at graph distance greater than one. -/
theorem unitPatchNorm_union_separated (X : SiteRows G D p) (hD : D ≠ 0)
    (A B : Finset V) (hd : Disjoint A B) (hs : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    unitPatchNorm X (A ∪ B) = unitPatchNorm X A * unitPatchNorm X B := by
  unfold unitPatchNorm
  rw [ReadoutBorn.bornPartialContraction_union_separated X hD A B hd hs,
    Finset.prod_union hd, div_mul_div_comm]

/-- On the contraction normalized by the individual sites the singleton
coefficient vanishes whenever the site norm is nonzero. -/
theorem unitPatchNorm_patchCoeff_singleton (X : SiteRows G D p) (hD : D ≠ 0) (v : V)
    (hv : partialContraction X {v} ≠ 0) : patchCoeff (unitPatchNorm X) {v} = 0 := by
  have h := patchCoeff_insert (unitPatchNorm X) (Finset.notMem_empty v)
  simpa [patchCoeff, unitPatchNorm, partialContraction_empty X hD, hv] using h

/-- The hard-core expansion at `y = 1`, indexed by the union of the family.
Its members are exactly the connected components of the union. The filter
excludes singleton components, and the empty union contributes one. -/
theorem unitPatchNorm_eq_sum_components (X : SiteRows G D p) (hD : D ≠ 0)
    (Λ : Finset V) (hne : ∀ v ∈ Λ, partialContraction X {v} ≠ 0) :
    unitPatchNorm X Λ =
      ∑ A ∈ Λ.powerset with ∀ v ∈ A, ∃ w ∈ A, G.Adj v w,
        letI : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
        ∏ C, patchCoeff (unitPatchNorm X) (componentPatch G A C) := by
  have h0 : unitPatchNorm X ∅ = 1 := by simp [unitPatchNorm, partialContraction_empty X hD]
  rw [norm_eq_sum_patchCoeff (unitPatchNorm X) Λ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  by_cases h : ∀ v ∈ A, ∃ w ∈ A, G.Adj v w
  · rw [ite_eq_left h]
    exact patchCoeff_eq_prod_components G _ h0 (unitPatchNorm_union_separated X hD) A
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv, hv'⟩ := h
    refine patchCoeff_eq_zero_of_isolated _ A v hv fun S hS ↦ ?_
    have hvS : v ∉ S := Finset.notMem_mono hS (Finset.notMem_erase v A)
    have hs : ∀ x ∈ ({v} : Finset V), ∀ w ∈ S, ¬G.Adj x w := by
      intro x hx w hw
      rw [Finset.mem_singleton.mp hx]
      exact hv' w (Finset.mem_erase.mp (hS hw)).2
    have hv1 : unitPatchNorm X {v} = 1 := by
      simp [unitPatchNorm, hne v ((Finset.mem_powerset.mp hA) hv)]
    rw [← Finset.singleton_union,
      unitPatchNorm_union_separated X hD _ _ (Finset.disjoint_singleton_left.mpr hvS) hs, hv1, one_mul]

end Contraction

/-- The degree-`j` Taylor polynomial `E_j` of the exponential at the origin. -/
def expTrunc (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ)

/-- Every even Taylor truncation is strictly positive on the entire real line. -/
theorem expTrunc_pos {j : ℕ} (hj : Even j) (x : ℝ) : 0 < expTrunc j x := by
  rcases le_or_gt 0 x with hx | hx
  · unfold expTrunc
    exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, by simp, by simp⟩
  · have hne : 0 ≠ x := hx.ne'
    obtain ⟨t, _, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := j) hne
      Real.contDiff_exp.contDiffOn
    have hpoly : taylorWithinEval Real.exp j (Set.uIcc 0 x) 0 x = expTrunc j x := by
      rw [taylor_within_apply, expTrunc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
          Real.contDiff_exp.contDiffAt Set.left_mem_uIcc,
        iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero,
        smul_eq_mul, mul_one, sub_zero, div_eq_mul_inv, mul_comm]
    rw [hpoly, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, sub_zero, pow_succ] at ht
    refine (Real.exp_pos x).trans_le (sub_nonpos.mp ?_)
    rw [ht]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos t).le (mul_nonpos_of_nonneg_of_nonpos (hj.pow_nonneg x) hx.le))
      (Nat.cast_nonneg _)

/-- The weight `W_h` for the supplied finite list of retained log monomials. -/
def correctionWeight {ι : Type*} (j : ℕ) (terms : Finset ι) (u : ι → ℝ) : ℝ :=
  ∏ α ∈ terms, expTrunc j (-u α)

/-- The correction is positive independently of the signs and sizes of the monomials. -/
theorem correctionWeight_pos {ι : Type*} {j : ℕ} (hj : Even j) (terms : Finset ι) (u : ι → ℝ) :
    0 < correctionWeight j terms u :=
  Finset.prod_pos fun _ _ ↦ expTrunc_pos hj _

/-- If all retained monomials vanish, the correction is exactly one. -/
theorem correctionWeight_eq_one {ι : Type*} (j : ℕ) (terms : Finset ι) (u : ι → ℝ)
    (hu : ∀ α ∈ terms, u α = 0) : correctionWeight j terms u = 1 := by
  refine Finset.prod_eq_one fun α hα ↦ ?_
  rw [hu α hα, neg_zero, expTrunc, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- The template normalization in the proof of `amp:thm:finitepowers`.
The index `k` records occurrences, so repeated patches in a monomial are allowed. -/
theorem correctionWeight_eq_one_of_unit_patches {ι κ : Type*}
    (j : ℕ) (z : Finset V → ℝ) (terms : Finset ι) (c : ι → ℝ)
    (factors : ι → Finset κ) (patch : ι → κ → Finset V)
    (hn : ∀ α ∈ terms, ∃ k ∈ factors α, (patch α k).Nonempty)
    (hz : ∀ α ∈ terms, ∀ k ∈ factors α, ∀ B ⊆ patch α k, z B = 1) :
    correctionWeight j terms
      (fun α ↦ c α * ∏ k ∈ factors α, patchCoeff z (patch α k)) = 1 := by
  refine correctionWeight_eq_one _ _ _ fun α hα ↦ ?_
  obtain ⟨k, hk, hne⟩ := hn α hα
  have hzero := patchCoeff_eq_zero_of_unit z (patch α k) hne (hz α hα k hk)
  rw [Finset.prod_eq_zero (f := fun i ↦ patchCoeff z (patch α i)) hk hzero, mul_zero]

end PEPSProofs.AmplitudeFinitePowers
