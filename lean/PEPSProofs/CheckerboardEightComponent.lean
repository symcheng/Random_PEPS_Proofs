import PEPSProofs.CheckerboardEightDimerTorus
import PEPSProofs.CheckerboardEightCore
import PEPSProofs.CheckerboardEightTerm
import PEPSProofs.CheckerboardEightPrice
import PEPSProofs.CheckerboardDirectTail

/-! The original sharp exterior contribution for each root, outcome and history.
The bound no longer depends on the history or the choice of the deletion order. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open TNLean.PEPS (TorusVertex torusGraph)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def shapeCharge (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  price L S.card (supportBoundaryCount Γ S) (totalCost he phase S) *
    Real.exp (neighborhoodLog Γ (permitted he phase) (closedSupportNeighborhood Γ S))

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem allowed_color (he : 2 ∣ L) (phase : ZMod 2) (x : TV) (hx : x ∈ permitted he phase) :
    color he phase x = 0 := by
  exact ite_eq_left (Finset.mem_filter.mp hx).2

omit [Fact (2 < L)] in
theorem shape_pos (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    0 < shapeCharge he phase S := by
  exact mul_pos (price_pos _ _ _ _) (Real.exp_pos _)

theorem component_of_tables (hs : Checked) (ht : SmallChecked)
    (hD : 8 ≤ D) (hL : 4 ≤ L) (he : 2 ∣ L) (phase : ZMod 2)
    (H : Finset TV) (y : H → Fin 2) (v : TV) (r : ℕ) (a : Fin 2)
    (hf : v ∉ H) (hK : insert v H ⊆ permitted he phase)
    (S : Finset TV) (hS : S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v) :
    CheckerboardDirect.moment D H y v r a 1 S ≤ ENNReal.ofReal (startCost D * shapeCharge he phase S) := by
  obtain ⟨hv, _, _⟩ := (mem_exteriorRootComponents _ _ _ _).mp hS
  have hH := (Finset.subset_insert v H).trans hK
  have hvK := hK (Finset.mem_insert_self _ _)
  have hB : v ∈ torusPrefixBall v r := by simp [torusPrefixBall]
  have hd := torus_dimer ht hD he phase hH y (torusPrefixBall v r)
  obtain ⟨C, hSC, hCW, hl, hE, hp⟩ :=
    chosen_core hD hL H _ hH y _ S v hB hS hd
  have ha := price_activity hs hD he phase H _ y hH (allowed_color he phase)
    (torusPrefixBall v r) S v hv hvK (connected_of_mem_exteriorRootComponents _ hS) a
  unfold CheckerboardDirect.moment
  rw [← lintegral_congr_ae (CheckerboardDirect.term_eq (G := Γ) (by omega : D ≠ 0)
    H y (torusPrefixBall v r) S v a (s := 1) zero_le_one le_rfl)]
  exact term_bound hD hH y _ S C v a hv hf hSC hCW hl hE (startCost_pos D).le
    (price_pos _ _ _ _).le hp ha

end PEPSProofs.ReadoutBorn.CheckerboardEight
