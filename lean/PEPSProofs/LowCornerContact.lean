import PEPSProofs.LowCornerDerivative
import PEPSProofs.LowCornerResample
import PEPSProofs.LowCornerPurityCharge

/-! The three terms of fd:eq:lowdelete for the original Gaussian graph.
Each endpoint keeps its own purity until the weighted child estimates. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate Kronecker ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection boundaryHaar
  boundaryRotatedObservable boundaryFactor)
open FrontierTracelessBasis (Direction numberedObservable)

open FrontierFive (Cut indexedObservable)
open UniformFrontier (haar)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)

open scoped Classical

variable [NeZero D] (h : Pair D p) (U U' : SpectProfile c x)

def profileExpense (T : SpectProfile c x) (z : gaussianGraphSamples G D p) :=
  let B := liftedInput c x hx h.bounds.1 h.bounds.2.2.1 z
  let es := checkerboardMixedHaarList c x ∅ h.bounds.1 h.bounds.2.2.1
  let k := p * D ^ ((c.profile x).1 + (c.profile x).2)
  let f := (haar D p (c.profile x).1 (c.profile x).2 : ℝ)
  expense es k f (B U - B U') (B T)

theorem conditional_bound (ho : 0 < (c.profile x).1) :
    ∀ᵐ z ∂gaussianGraphLaw G D p, conditionalError c x hx U U' z ≤
      (profileExpense c x hx h U U' U z + profileExpense c x hx h U U' U' z) / 2 := by
  have hD := h.bounds.1
  have hp := h.bounds.2.2.1
  have hn := row_count c x h ho
  let _ : NeZero (p * D ^ (c.profile x).2 * D ^ (c.profile x).1) := ⟨by omega⟩
  filter_upwards [Cut.gaussianCut_trace_ne_zero_ae (G := G) (NeZero.ne D) hp] with z hz
  have ht := lifted_density c x hx hD hp z U (hz _ _)
  have hr := lifted_density c x hx hD hp z U' (hz _ _)
  let es := checkerboardMixedHaarList c x ∅ hD hp
  have hh := reading_price es ho hn ht.1 ht.2 hr.1 hr.2
  unfold conditionalError
  rw [trial_integral c x hx hD hp]
  refine hh.trans_eq ?_
  dsimp only [profileExpense]
  rw [rowFactor_eq, row_size_eq]

def totalPrice :=
  let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U.val U'.val
  let k := p * D ^ ((c.profile x).1 + (c.profile x).2)
  let f := (haar D p (c.profile x).1 (c.profile x).2 : ℝ)
  let r := ∏ y ∈ c.spectatorSites x, (haar D p (c.profile y).1 (c.profile y).2 : ℝ)
  charge k f r (branch D p c x true E) (branch D p c x false E)

theorem profileExpense_bound (T : SpectProfile c x)
    (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hu : c.freshNeighbors x ⊆ U.val) (hb : c.freshNeighbors x ⊆ U'.val)
    (ht : c.freshNeighbors x ⊆ T.val) :
    let μ := gaussianGraphLaw G D p
    Integrable (profileExpense c x hx h U U' T) μ ∧
      (∫ z, profileExpense c x hx h U U' T z ∂μ) ≤ totalPrice (D := D) (p := p) c x U U' := by
  have hD := h.bounds.1
  have hp := h.bounds.2.2.1
  have hf : 0 ≤ (haar D p (c.profile x).1 (c.profile x).2 : ℝ) := by
    exact_mod_cast UniformFrontier.haar_nonneg hD hp ho (c.profile x).2
  have hr := FrontierHaar.boundaryFactor_nonneg (checkerboardMixedHaarList c x ∅ hD hp)
  unfold totalPrice
  rw [← spectator_factor c x hD hp]
  exact charge_weighted h c x hx U.val U'.val T.val hdeg ho hu hb ht
    U.property U'.property T.property hf hr

include hx h in
/-- Normalized deletion with both spectator and fresh sites active.
The estimate already includes the expectation over the exterior. -/
theorem deletion_bound (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hxu : x ∈ U.val) (hxb : x ∈ U'.val)
    (hu : c.freshNeighbors x ⊆ U.val) (hb : c.freshNeighbors x ⊆ U'.val) :
    c.gaussianErrorMean (D := D) (p := p) U.val U'.val ≤ totalPrice (D := D) (p := p) c x U U' := by
  have hp := h.bounds.2.2.1
  let _ : NeZero p := ⟨by omega⟩
  obtain ⟨hi, he⟩ := error_resampling (D := D) c x hx U U' hp hxu hxb
  obtain ⟨h₁, hb₁⟩ := profileExpense_bound c x hx h U U' U hdeg ho hu hb hu
  obtain ⟨h₂, hb₂⟩ := profileExpense_bound c x hx h U U' U' hdeg ho hu hb hb
  have hs : Integrable (fun z ↦ profileExpense c x hx h U U' U z +
      profileExpense c x hx h U U' U' z) (gaussianGraphLaw G D p) := h₁.add h₂
  rw [he]
  refine (integral_mono_ae hi (hs.div_const 2) (conditional_bound c x hx h U U' ho)).trans ?_
  rw [integral_div, integral_add h₁ h₂]
  linarith only [hb₁, hb₂]

include h in
theorem active_contact (S : Finset V) (w : V) (hdeg : G.degree x = 4)
    (ho : 0 < (c.profile x).1) (hs : c.selected.image Prod.fst ⊆ S)
    (hf : c.freshNeighbors x ⊆ S) : ActiveContact D p S w c x := by
  have hxu : x ∈ S := by
    apply hs
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ho
    exact (c.mem_selectedEndpoints x).mpr ⟨y, Cut.mem_selectedAt.mp hy⟩
  have hspec : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ S := by
    rw [checkerboardSpectatorCut_endpoints]
    exact (Finset.erase_subset _ _).trans hs
  have hinc := Finset.subset_insert w S
  let P : SpectProfile c x := ⟨S, hspec⟩
  let P' : SpectProfile c x := ⟨insert w S, hspec.trans hinc⟩
  have hb := deletion_bound c x (c.root_not_removed _ ho) h P P' hdeg ho hxu
    (hinc hxu) hf (hf.trans hinc)
  unfold totalPrice at hb
  simp only [Nat.cast_mul, Nat.cast_pow] at hb
  exact hb

end PEPSProofs.LowCorner
