import PEPSProofs.CheckerboardWardMask
import PEPSProofs.CheckerboardSignedCavityBridge

/-! Actual augmented child states in fd:eq:checker6purity. A white site
carries the fresh edge and its own physical label. All old selected
edges remain in a separate register. -/

open Matrix Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed)

theorem cbWard_fresh_remaining (y : c.freshNeighbors x) :
    y.val ∉ (c.fullDeletion x).removed := by
  obtain ⟨hy, hr⟩ := Finset.mem_sdiff.mp y.property
  change y.val ∉ insert x c.removed
  exact fun h ↦ (G.mem_neighborFinset x _ |>.mp hy).ne
    ((mem_insert.mp h).resolve_right hr).symm

def cbWardFreshSites : c.freshNeighbors x ≃ (c.fullDeletion x).AugmentedSite (c.freshNeighbors x) where
  toFun y := ⟨⟨y.val, cbWard_fresh_remaining c x y⟩, y.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cbWardWhiteSites : c.FreshEdge x ≃ (c.fullDeletion x).AugmentedSite (c.freshNeighbors x) :=
  (c.freshEdgeNeighborEquiv x hx).trans (cbWardFreshSites c x)

def cbWardFreshMask (J : Finset V) : Finset (c.FreshEdge x) :=
  univ.filter fun l ↦ (c.freshEdgeNeighborEquiv x hx l).val ∈ J

include hx in
theorem cbWard_fresh_card : Fintype.card (c.FreshEdge x) = (c.freshNeighbors x).card := by
  rw [Fintype.card_congr (c.freshEdgeNeighborEquiv x hx), Fintype.card_coe]

theorem cbWard_mask_card {J : Finset V} (hJ : J ⊆ c.freshNeighbors x) :
    (cbWardFreshMask c x hx J).card = J.card := by
  let e := c.freshEdgeNeighborEquiv x hx
  refine Finset.card_bij (fun i _ ↦ (e i).val) (fun i hi ↦ (mem_filter.mp hi).2) ?_ ?_
  · exact fun i _ j _ he ↦ e.injective (Subtype.ext he)
  · intro y hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hJ hy⟩
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val hi⟩
    change (e i).val ∈ J
    rwa [hi]

abbrev CbWardOld := c.OtherSelectedEdge x → Fin 6
abbrev CbWardWhiteRegister (r : ℕ) := c.FreshEdge x → HigherWard.White r
abbrev CbWardPhysicalRows (r : ℕ) := (c.fullDeletion x).AugmentedRows (c.freshNeighbors x) r

def cbWardPhysicalRows (r : ℕ) :
    (c.FreshEdge x → Fin r) ≃ CbWardPhysicalRows c x r :=
  (cbWardWhiteSites c x hx).arrowCongr (Equiv.refl _)

def cbWardChildIndex (r : ℕ) :
    (CbWardWhiteRegister c x r × CbWardOld c x) ≃
      (((c.FreshEdge x → Fin 6) × CbWardOld c x) × CbWardPhysicalRows c x r) where
  toFun q := (((cbWardRegisters _ r q.1).1, q.2), cbWardPhysicalRows c x hx r (cbWardRegisters _ r q.1).2)
  invFun q := ((cbWardRegisters _ r).symm (q.1.1, (cbWardPhysicalRows c x hx r).symm q.2), q.1.2)
  left_inv q := by simp
  right_inv q := by simp

variable {r : ℕ}

def cbWardChild (A : SiteRows G 6 r) (U : Finset V) :=
  let e := cbWardChildIndex c x hx r
  (checkerboardChildAugmentedMarginal c x hx A U (c.freshNeighbors x)).submatrix e e

def cbWardChildDensity (A : SiteRows G 6 r) (U : Finset V) : HigherWard.Op (c.FreshEdge x) r :=
  Matrix.partialTraceRight (cbWardChild c x hx A U)

theorem cbWard_child_psd (A : SiteRows G 6 r) (U : Finset V) :
    (cbWardChild c x hx A U).PosSemidef := by
  unfold cbWardChild checkerboardChildAugmentedMarginal
  exact (((((c.fullDeletion x).augmentedState_posSemidef A U (c.freshNeighbors x)).submatrix
    _).partialTraceRight).submatrix _)

theorem cbWard_child_density (A : SiteRows G 6 r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U) (ht : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    (cbWardChildDensity c x hx A U).PosSemidef ∧ (cbWardChildDensity c x hx A U).trace = 1 := by
  refine ⟨(cbWard_child_psd c x hx A U).partialTraceRight, ?_⟩
  rw [cbWardChildDensity, Matrix.trace_partialTraceRight, cbWardChild, Matrix.trace_submatrix_equiv]
  exact (checkerboardChildAugmentedMarginal_density c x hx A U _ hU ht).2

theorem cbWard_child_physical (A : SiteRows G 6 r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U)
    (i j : c.FreshEdge x → Fin 6) (q s : CbWardOld c x) :
    (∑ p : c.FreshEdge x → Fin r,
      cbWardChild c x hx A U ((cbWardRegisters _ r).symm (i, p), q)
        ((cbWardRegisters _ r).symm (j, p), s)) =
      c.contactInput x hx A U (i, q) (j, s) := by
  rw [← checkerboardChildMarginal_cutState,
    ← checkerboardChildAugmentedMarginal_trace_physical c x hx A U _ hU, partialTraceRight_apply]
  refine Fintype.sum_equiv (cbWardPhysicalRows c x hx r) _ _ fun p ↦ ?_
  simp only [cbWardChild, Matrix.submatrix_apply, cbWardChildIndex, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply]

theorem cbWard_child_input (A : SiteRows G 6 r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U) :
    (cbWardReduced (cbWardChildDensity c x hx A U))ᵀ = cbWardInput c x hx A U := by
  ext i j
  simp only [cbWardInput, checkerboardRootInputCoefficient, checkerboardChildMarginal_cutState,
    cbWardChildDensity, cbWardReduced, Matrix.transpose_apply, partialTraceRight_apply,
    Matrix.submatrix_apply]
  rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ cbWard_child_physical c x hx A hU j i r r

theorem cbWard_child_purity (A : SiteRows G 6 r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U) :
    ‖cbWardReduced (cbWardChildDensity c x hx A U)‖ ^ 2 = ‖cbWardInput c x hx A U‖ ^ 2 := by
  rw [← cbWard_child_input c x hx A hU, Matrix.frobenius_norm_transpose]

end PEPSProofs.ReadoutBorn
