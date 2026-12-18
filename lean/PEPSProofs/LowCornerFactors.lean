import PEPSProofs.LowCornerRoot
import PEPSProofs.LowCornerPurityTransport
import PEPSProofs.LowCornerStepActive
import PEPSProofs.CheckerboardSignedGraphNumerator

/-! Identification of the row and spectator prices on unmeasured profiles. -/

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

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V)

theorem rowFactor_eq (o t : ℕ) [NeZero D] :
    rowFactor D (p * D ^ t) o = (haar D p o t : ℝ) := by
  have hD : 1 ≤ D ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne D))
  simp [rowFactor, haar, UniformFrontier.allRows, UniformFrontier.bathRows, Nat.cast_sub hD]

theorem spectator_sites :
    (checkerboardSpectatorCut c x).selectedEndpoints = c.spectatorSites x := by
  rw [checkerboardSpectatorCut_endpoints]
  ext v
  simp only [Cut.spectatorSites, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  refine and_congr_right fun _ ↦ ⟨c.selectedEndpoints_profile_pos v, fun hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hv
  exact (c.mem_selectedEndpoints v).mpr ⟨w, Cut.mem_selectedAt.mp hw⟩

theorem spectator_factor [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) :
    boundaryFactor (checkerboardMixedHaarList c x ∅ hD hp) =
      ∏ y ∈ c.spectatorSites x, (haar D p (c.profile y).1 (c.profile y).2 : ℝ) := by
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let I := (c.fullDeletion x).AugmentedSite S
  let f := checkerboardMixedHaarEndpointAt c x ∅ hD hp
  let F (y : V) := (haar D p (c.profile y).1 (c.profile y).2 : ℝ)
  have hn (v : V) (hv : v ∈ S) : v ∉ (c.fullDeletion x).removed := by
    unfold S at hv
    rw [checkerboardSpectatorCut_endpoints] at hv
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
    change v ∉ insert x c.removed
    simp [hne, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hm)]
  let e : I ≃ S := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun v := ⟨⟨v.val, hn v v.property⟩, v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have he (v : I) : (f v).factor = F v.val.val := by
    simp only [f, checkerboardMixedHaarEndpointAt, Finset.notMem_empty, ite_false,
      Cut.cutHaarEndpointAt_factor_eq]
    rfl
  rw [checkerboardMixedHaarList, boundaryFactor, Cut.haarListOfFn_eq, List.map_ofFn,
    List.prod_ofFn, ← spectator_sites]
  refine ((Fintype.equivFin I).symm.prod_comp (fun v ↦ (f v).factor)).trans ?_
  simp_rw [he]
  exact (e.prod_comp (fun v ↦ F v.val)).trans (Finset.prod_coe_sort _ F)

theorem row_count (h : Pair D p) (ho : 0 < (c.profile x).1) :
    6 ≤ p * D ^ (c.profile x).2 * D ^ (c.profile x).1 := by
  obtain ⟨hd, _, _, hp⟩ := h.bounds
  have hd₀ : 1 ≤ D := by omega
  rw [mul_assoc, ← pow_add]
  exact hp.trans (Nat.mul_le_mul_left _ (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < D)
      (by omega : 1 ≤ (c.profile x).2 + (c.profile x).1)))

theorem row_size_eq (o t : ℕ) : p * D ^ t * D ^ o = p * D ^ (o + t) := by
  rw [mul_assoc, ← pow_add, add_comm]

end PEPSProofs.LowCorner
