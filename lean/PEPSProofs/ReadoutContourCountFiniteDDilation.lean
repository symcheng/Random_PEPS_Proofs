import PEPSProofs.ReadoutContourCountFiniteDDilationTorusStep
import PEPSProofs.ReadoutDeletionTorusOrder

/-! The sharp closed-neighborhood perimeter bound in the finite-D
readout estimate. A sparse planar opening supplies the predecessor order. -/

open TNLean.PEPS (TorusVertex torusGraph)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "Γ" => torusGraph L L

private theorem torus_closedNeighborhood_singleton_perimeter_le (r : TorusVertex L L) :
    supportBoundaryCount Γ (closedSupportNeighborhood Γ {r}) ≤ 12 := by
  classical
  let T := (Γ).neighborFinset r
  have hN : closedSupportNeighborhood Γ {r} = {r} ∪ T := by
    ext v
    simp [mem_closedSupportNeighborhood_iff, T]
  have hDisjoint : Disjoint ({r} : Finset (TorusVertex L L)) T := by
    simp [T]
  have hT : T.card = 4 := torus_degree_four r
  have hb : supportBoundaryCount Γ {r} = 4 := by
    have hSame : (Γ).neighborFinset r \ {r} = (Γ).neighborFinset r := by
      exact Finset.sdiff_eq_self_of_disjoint hDisjoint.symm
    rw [supportBoundaryCount, Finset.sum_singleton, hSame]
    exact hT
  have hCharge (v) (hv : v ∈ T) : ((Γ).neighborFinset v ∩ {r}).card = 1 := by
    have ha : r ∈ (Γ).neighborFinset v := ((Γ).mem_neighborFinset _ _).mpr (((Γ).mem_neighborFinset _ _).mp hv).symm
    have hSame : (Γ).neighborFinset v ∩ {r} = {r} := by
      simp [ha]
    simp [hSame]
  have hs : (∑ v ∈ T, ((Γ).neighborFinset v ∩ {r}).card) = 4 := by
    rw [Finset.sum_congr rfl hCharge]
    simp [hT]
  have hBound := supportBoundaryCount_union_add_contacts_le Γ {r} T hDisjoint torus_degree_four
  rw [hb, hs, hT, ← hN] at hBound
  omega

/-- Using `k` one-predecessor steps, the closed neighborhood has
perimeter at most `12 + 2*k`. -/
theorem torus_closedNeighborhood_perimeter_le_of_peeling (J : SimpleGraph (TorusVertex L L)) [DecidableRel J.Adj]
    (hJ : J ≤ Γ) {r : TorusVertex L L} {S : Finset (TorusVertex L L)} {k : ℕ} (p : RootedPeeling J r S k) :
    supportBoundaryCount Γ (closedSupportNeighborhood Γ S) ≤ 12 + 2 * k := by
  induction p with
  | root => simpa using torus_closedNeighborhood_singleton_perimeter_le r
  | @append S k x _ _ hOne hTwo ih =>
    have h := torus_closedNeighborhood_perimeter_insert_le J hJ S x hOne hTwo
    omega

/-- The exact sharp dilation estimate on an actual torus, including
winding supports. The inequality is multiplied by the side length. -/
theorem torus_closedNeighborhood_perimeter_mul_le (S : Finset (TorusVertex L L)) (r : S)
    (hS : ((Γ).induce (S : Set (TorusVertex L L))).Connected) :
    supportBoundaryCount Γ (closedSupportNeighborhood Γ S) * L ≤
      (supportBoundaryCount Γ S + 8) * L + 4 * S.card := by
  obtain ⟨J, dec, k, hJ, hp, hk⟩ := torus_rootedDeletionPeeling S r hS
  let : DecidableRel J.Adj := dec
  have hB := torus_closedNeighborhood_perimeter_le_of_peeling J hJ hp
  calc
    _ ≤ (12 + 2 * k) * L := Nat.mul_le_mul_right _ hB
    _ = (2 * k + 4) * L + 8 * L := by ring
    _ ≤ _ := by rw [Nat.add_mul (supportBoundaryCount Γ S) 8 L]; omega

/-- Closed-neighborhood perimeter is at most `b + 8 + 4*n/L`,
with the same finite-size correction as in the manuscript. -/
theorem torus_closedNeighborhood_perimeter_le (S : Finset (TorusVertex L L)) (r : S)
    (hS : ((Γ).induce (S : Set (TorusVertex L L))).Connected) :
    (supportBoundaryCount Γ (closedSupportNeighborhood Γ S) : ℝ) ≤
      (supportBoundaryCount Γ S : ℝ) + 8 + 4 * (S.card : ℝ) / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hMul : (supportBoundaryCount Γ (closedSupportNeighborhood Γ S) : ℝ) * L ≤
      ((supportBoundaryCount Γ S : ℝ) + 8) * L + 4 * S.card := by
    exact_mod_cast torus_closedNeighborhood_perimeter_mul_le S r hS
  have hR := (le_div_iff₀ hL).mpr hMul
  rwa [add_div, mul_div_cancel_right₀ _ hL.ne'] at hR

end PEPSProofs.ReadoutBorn
