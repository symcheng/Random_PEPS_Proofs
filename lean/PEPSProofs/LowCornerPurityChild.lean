import PEPSProofs.LowCornerPurityIteration
import PEPSProofs.CheckerboardSignedCavityBridge
import PEPSProofs.CheckerboardDeletionRectangular
import PEPSProofs.CheckerboardMixedSpectatorReadout
import PEPSProofs.CheckerboardGraphSignedTilt
import PEPSProofs.FrontierCutLaw
import PEPSProofs.FrontierContactScalarMass

/-! A child state groups each fresh bond with its physical index.
The untouched selected bonds supply the spectator label for the
product Haar estimate. -/

open Matrix Finset MeasureTheory PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight readRight_apply)
open FrontierTracelessBasis (Direction)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

def inputDensity (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :=
  checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState A U)

theorem input_range (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    ‖inputDensity c x hx A U‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  let d := c.fullDeletion x
  by_cases ht : (d.cutGram A U).trace = 0
  · have he : d.cutState A U = 0 := by simp [Cut.cutState, ht]
    have h0 : inputDensity c x hx A U = 0 := by
      unfold inputDensity
      rw [he]
      ext i j
      simp [checkerboardRootInputCoefficient, checkerboardChildMarginal, Matrix.partialTraceRight_apply]
    simp [h0]
  exact FrontierHaar.frobenius_sq_le_one_of_density _
    (checkerboardRootInputCoefficient_posSemidef c x hx _ (d.cutState_posSemidef A U))
    (checkerboardRootInputCoefficient_trace c x hx A U ht)

theorem measurable_inputDensity (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      inputDensity c x hx (gaussianGraphRows z) U) := by
  have hm := (c.scalarFullDeletion x).measurable_gaussianSelectedState (D := D) (p := p) U
  let e := (c.scalarFullSelectedEquiv x hx).arrowCongr (Equiv.refl (Fin D))
  apply Measurable.of_eval_matrix
  intro i j
  simp only [inputDensity, checkerboardRootInputCoefficient, checkerboardChildMarginal_cutState,
    c.partialTraceRight_contactInput_eq_scalarFull x hx, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact hm.eval_matrix (i := e.symm j) (j := e.symm i)

variable (c : Cut G) (x : V) (hx : x ∉ c.removed)

theorem fresh_remaining (y : c.freshNeighbors x) :
    y.val ∉ (c.fullDeletion x).removed := by
  obtain ⟨hy, hr⟩ := Finset.mem_sdiff.mp y.property
  change y.val ∉ insert x c.removed
  exact fun h ↦ (G.mem_neighborFinset x _ |>.mp hy).ne
    ((mem_insert.mp h).resolve_right hr).symm

def freshSites : c.freshNeighbors x ≃ (c.fullDeletion x).AugmentedSite (c.freshNeighbors x) where
  toFun y := ⟨⟨y.val, fresh_remaining c x y⟩, y.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def inputSites : c.FreshEdge x ≃ (c.fullDeletion x).AugmentedSite (c.freshNeighbors x) :=
  (c.freshEdgeNeighborEquiv x hx).trans (freshSites c x)

def freshMask (J : Finset V) : Finset (c.FreshEdge x) :=
  univ.filter fun l ↦ (c.freshEdgeNeighborEquiv x hx l).val ∈ J

include hx in
theorem fresh_card : Fintype.card (c.FreshEdge x) = (c.freshNeighbors x).card := by
  rw [Fintype.card_congr (c.freshEdgeNeighborEquiv x hx), Fintype.card_coe]

theorem mask_card {J : Finset V} (hJ : J ⊆ c.freshNeighbors x) :
    (freshMask c x hx J).card = J.card := by
  let e := c.freshEdgeNeighborEquiv x hx
  refine Finset.card_bij (fun i _ ↦ (e i).val) (fun i hi ↦ (mem_filter.mp hi).2) ?_ ?_
  · exact fun i _ j _ he ↦ e.injective (Subtype.ext he)
  · intro y hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hJ hy⟩
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val hi⟩
    change (e i).val ∈ J
    rwa [hi]

abbrev Old (D : ℕ) := c.OtherSelectedEdge x → Fin D
abbrev Wires (D r : ℕ) := c.FreshEdge x → Leg D r
abbrev PhysicalRows (r : ℕ) := (c.fullDeletion x).AugmentedRows (c.freshNeighbors x) r

def physicalRows (r : ℕ) :
    (c.FreshEdge x → Fin r) ≃ PhysicalRows c x r :=
  (inputSites c x hx).arrowCongr (Equiv.refl _)

def childIndex (D r : ℕ) :
    (Wires c x D r × Old c x D) ≃
      (((c.FreshEdge x → Fin D) × Old c x D) × PhysicalRows c x r) where
  toFun q := (((registers _ D r q.1).1, q.2), physicalRows c x hx r (registers _ D r q.1).2)
  invFun q := ((registers _ D r).symm (q.1.1, (physicalRows c x hx r).symm q.2), q.1.2)
  left_inv q := by simp
  right_inv q := by simp

variable {r : ℕ}

def childState (A : SiteRows G D r) (U : Finset V) :=
  let e := childIndex c x hx D r
  (checkerboardChildAugmentedMarginal c x hx A U (c.freshNeighbors x)).submatrix e e

def childDensity (A : SiteRows G D r) (U : Finset V) : FreshJoint (c.FreshEdge x) D r :=
  Matrix.partialTraceRight (childState c x hx A U)

theorem child_psd (A : SiteRows G D r) (U : Finset V) :
    (childState c x hx A U).PosSemidef := by
  unfold childState checkerboardChildAugmentedMarginal
  exact (((((c.fullDeletion x).augmentedState_posSemidef A U (c.freshNeighbors x)).submatrix
    _).partialTraceRight).submatrix _)

theorem child_density (A : SiteRows G D r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U) (ht : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    (childDensity c x hx A U).PosSemidef ∧ (childDensity c x hx A U).trace = 1 := by
  refine ⟨(child_psd c x hx A U).partialTraceRight, ?_⟩
  rw [childDensity, Matrix.trace_partialTraceRight, childState, Matrix.trace_submatrix_equiv]
  exact (checkerboardChildAugmentedMarginal_density c x hx A U _ hU ht).2

theorem child_physical (A : SiteRows G D r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U)
    (i j : c.FreshEdge x → Fin D) (q s : Old c x D) :
    (∑ p : c.FreshEdge x → Fin r,
      childState c x hx A U ((registers _ D r).symm (i, p), q)
        ((registers _ D r).symm (j, p), s)) =
      c.contactInput x hx A U (i, q) (j, s) := by
  rw [← checkerboardChildMarginal_cutState,
    ← checkerboardChildAugmentedMarginal_trace_physical c x hx A U _ hU, partialTraceRight_apply]
  refine Fintype.sum_equiv (physicalRows c x hx r) _ _ fun p ↦ ?_
  simp only [childState, Matrix.submatrix_apply, childIndex, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply]

theorem child_input (A : SiteRows G D r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U) :
    (reduced (childDensity c x hx A U))ᵀ = inputDensity c x hx A U := by
  ext i j
  simp only [inputDensity, checkerboardRootInputCoefficient, checkerboardChildMarginal_cutState,
    childDensity, reduced, Matrix.transpose_apply, partialTraceRight_apply,
    Matrix.submatrix_apply]
  rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ child_physical c x hx A hU j i r r

theorem child_purity (A : SiteRows G D r) {U : Finset V}
    (hU : c.freshNeighbors x ⊆ U) :
    ‖reduced (childDensity c x hx A U)‖ ^ 2 = ‖inputDensity c x hx A U‖ ^ 2 := by
  rw [← child_input c x hx A hU, Matrix.frobenius_norm_transpose]

variable (A : SiteRows G D r) (U B : Finset V)

def childSignal (F : Matrix (Old c x D) (Old c x D) ℂ) :
    FreshJoint (c.FreshEdge x) D r :=
  readRight (childState c x hx A U - childState c x hx A B) F

theorem child_signal_hermitian (F : Matrix (Old c x D) (Old c x D) ℂ)
    (hf : F.IsHermitian) : (childSignal c x hx A U B F).IsHermitian := by
  exact readRight_isHermitian _ ((child_psd c x hx A U).isHermitian.sub
    (child_psd c x hx A B).isHermitian) _ hf

theorem child_signal_physical (F : Matrix (Old c x D) (Old c x D) ℂ)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B) :
    reduced (childSignal c x hx A U B F) =
      readRight (c.contactInput x hx A U - c.contactInput x hx A B) F := by
  ext i j
  simp only [reduced, childSignal, partialTraceRight_apply,
    Matrix.submatrix_apply, readRight_apply, Matrix.sub_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, child_physical c x hx A hU,
    child_physical c x hx A hB]

local instance : DecidableEq (c.OtherSelectedEdge x) := Classical.decEq _

abbrev OldLabel (D : ℕ) (keep : Bool) : Type _ :=
  if keep then (c.OtherSelectedEdge x → Direction D) else PUnit

instance oldLabelFintype (D : ℕ) (keep : Bool) : Fintype (OldLabel c x D keep) := by
  cases keep
  · change Fintype PUnit
    infer_instance
  · change Fintype (c.OtherSelectedEdge x → Direction D)
    infer_instance

def oldProbe (D : ℕ) : (keep : Bool) → OldLabel c x D keep →
    Matrix (Old c x D) (Old c x D) ℂ
  | true, j => indexedObservable j
  | false, _ => 1

theorem old_hermitian (keep : Bool) (i : OldLabel c x D keep) :
    (oldProbe c x D keep i).IsHermitian := by
  cases keep
  · exact Matrix.isHermitian_one
  · exact indexedObservable_isHermitian i

def childSignals (keep : Bool) (i : OldLabel c x D keep) : FreshJoint (c.FreshEdge x) D r :=
  childSignal c x hx A U B (oldProbe c x D keep i)

theorem child_signals_hermitian (keep : Bool) (i : OldLabel c x D keep) :
    (childSignals c x hx A U B keep i).IsHermitian := by
  exact child_signal_hermitian c x hx A U B _ (old_hermitian c x keep i)

end PEPSProofs.LowCorner
