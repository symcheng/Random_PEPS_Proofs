import PEPSProofs.CheckerboardWardChild
import PEPSProofs.CheckerboardWardHigherRotation
import PEPSProofs.CheckerboardRootHaarSigned

/-! Read out the old selected legs of the two augmented child states.
Both branches of fd:eq:checker6children use the same white rotation. -/

open Matrix Finset MeasureTheory ManyBody
open scoped Matrix Kronecker Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierParseval (readRight readRight_apply)
open FrontierTracelessBasis (Direction)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) {r : ℕ} (A : SiteRows G 6 r) (U B : Finset V)

def cbWardChildSignal (F : Matrix (CbWardOld c x) (CbWardOld c x) ℂ) :
    HigherWard.Op (c.FreshEdge x) r :=
  readRight (cbWardChild c x hx A U - cbWardChild c x hx A B) F

theorem cbWard_child_signal_hermitian (F : Matrix (CbWardOld c x) (CbWardOld c x) ℂ)
    (hf : F.IsHermitian) : (cbWardChildSignal c x hx A U B F).IsHermitian := by
  exact readRight_isHermitian _ ((cbWard_child_psd c x hx A U).isHermitian.sub
    (cbWard_child_psd c x hx A B).isHermitian) _ hf

theorem cbWard_child_signal_physical (F : Matrix (CbWardOld c x) (CbWardOld c x) ℂ)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B) :
    cbWardReduced (cbWardChildSignal c x hx A U B F) =
      readRight (c.contactInput x hx A U - c.contactInput x hx A B) F := by
  ext i j
  simp only [cbWardReduced, cbWardChildSignal, partialTraceRight_apply,
    Matrix.submatrix_apply, readRight_apply, Matrix.sub_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, cbWard_child_physical c x hx A hU,
    cbWard_child_physical c x hx A hB]

local instance (J : Finset (c.FreshEdge x)) : DecidableEq ↥J :=
  Subtype.instDecidableEq
theorem cbWard_child_signal_energy (F : Matrix (CbWardOld c x) (CbWardOld c x) ℂ)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B) (J : Finset V) :
    cbWardEnergy (cbWardFreshMask c x hx J) (cbWardChildSignal c x hx A U B F) =
      ∑ j : cbWardFreshMask c x hx J → Direction 6,
        ‖(regionMatrix (readRight (c.contactInput x hx A U - c.contactInput x hx A B) F)
          (cbWardFreshMask c x hx J) * indexedObservable j).trace‖ ^ 2 := by
  rw [cbWard_energy_marginal, cbWard_child_signal_physical c x hx A U B F hU hB]

local instance : DecidableEq (c.OtherSelectedEdge x) := Classical.decEq _

abbrev CbWardProbeIndex (keep : Bool) : Type _ :=
  if keep then (c.OtherSelectedEdge x → Direction 6) else PUnit

instance cbWardProbeIndexFintype (keep : Bool) : Fintype (CbWardProbeIndex c x keep) := by
  cases keep
  · change Fintype PUnit
    infer_instance
  · change Fintype (c.OtherSelectedEdge x → Direction 6)
    infer_instance

def cbWardOldProbe : (keep : Bool) → CbWardProbeIndex c x keep →
    Matrix (CbWardOld c x) (CbWardOld c x) ℂ
  | true, j => indexedObservable j
  | false, _ => 1

theorem cbWard_old_hermitian (keep : Bool) (i : CbWardProbeIndex c x keep) :
    (cbWardOldProbe c x keep i).IsHermitian := by
  cases keep
  · exact Matrix.isHermitian_one
  · exact indexedObservable_isHermitian i

/-- For two physical rows use the sharper six-copy table. From three
rows on, the four-copy estimate bounds both moments uniformly. -/
def cbWardRowPrice (r : ℕ) (second : Bool) (j : ℕ) : ℝ :=
  if r = 2 then cbWardLegPrice second j else 1 / 8

def cbWardChildError (keep : Bool) (J : Finset V) (W : HigherWard.Rotations (c.FreshEdge x) r) : ℝ :=
  ∑ i : CbWardProbeIndex c x keep, cbWardWhiteError (cbWardFreshMask c x hx J)
    (cbWardChildSignal c x hx A U B (cbWardOldProbe c x keep i)) W

/-- Fixed tensor sample, arbitrary comparison profiles and purity profile.
The input and the two signals all see the very same three Haar matrices. -/
theorem cbWard_child_rotation_bound (hr : 1 < r) (keep : Bool) {J : Finset V}
    (hJ : J ⊆ c.freshNeighbors x) (h3 : (c.freshNeighbors x).card = 3)
    (A' : SiteRows G 6 r) {T : Finset V} (hT : c.freshNeighbors x ⊆ T)
    (ht : ((c.fullDeletion x).cutGram A' T).trace ≠ 0) {w : ℝ} (hw : 0 ≤ w) :
    let μ := cbWardHaar (c.FreshEdge x) (HigherWard.White r)
    let H := cbWardWhitePurity (cbWardChildDensity c x hx A' T)
    let X := fun W ↦ w * cbWardChildError c x hx A U B keep J W
    (∫ W, H W * X W ∂μ) ≤ cbWardRowPrice r false J.card * ∫ W, X W ∂μ ∧
    (∫ W, H W ^ 2 * X W ∂μ) ≤ cbWardRowPrice r true J.card * ∫ W, X W ∂μ := by
  obtain ⟨hp, htr⟩ := cbWard_child_density c x hx A' hT ht
  have hL := (cbWard_fresh_card c x hx).trans h3
  let M := fun i ↦ cbWardChildSignal c x hx A U B (cbWardOldProbe c x keep i)
  have hM (i) : (M i).IsHermitian :=
    cbWard_child_signal_hermitian c x hx A U B _ (cbWard_old_hermitian c x keep i)
  by_cases he : r = 2
  · subst r
    have h := cbWard_summed_rotation (cbWardFreshMask c x hx J) _ hL hp htr M hM hw
    rw [cbWard_mask_card c x hx hJ] at h
    exact h
  · simp only [cbWardRowPrice, ite_eq_right he]
    exact HigherWard.summed_rotation (cbWardFreshMask c x hx J) _ (by omega) hL hp htr M hM hw

end PEPSProofs.ReadoutBorn
