import PEPSProofs.AmplitudeFinitePowersLocalCut
import PEPSProofs.AmplitudeFinitePowersPacking

/-! Local detours improve the pinned two-replica bound to a volume cost of order D⁻⁴. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {S : Finset (TorusVertex L L)}

theorem cut_energy (D : ℕ) {w : TV} (hw : w ∉ S) :
    energy TG D S.powerset =
      ∑ F ∈ S.powerset.image (wickBoundaryEdges TG), (D : ℝ)⁻¹ ^ F.card := by
  have hi : Set.InjOn (wickBoundaryEdges TG) (↑S.powerset : Set (Finset TV)) := by
    intro A ha B hb he
    exact gridCut_inj true hw ha hb (by rw [gridCut, gridCut, he])
  rw [Finset.sum_image hi]
  simp only [energy, card_wickBoundaryEdges]

theorem cut_touching {A : Finset TV} (ha : A ⊆ S) : wickBoundaryEdges TG A ⊆ touching S := by
  intro e he
  exact gridCut_subset (horizontal e) ha (Finset.mem_filter.mpr ⟨he, rfl⟩)

theorem quartic_energy (D : ℕ) [NeZero D] (hL : 7 ≤ L) {w : TV} (hw : w ∉ S) :
    energy TG D S.powerset ≤ Real.exp (4 * S.card * ((2 : ℝ) ^ 676 * (D : ℝ)⁻¹ ^ 4)) := by
  rw [cut_energy D hw]
  let near := fun e : Edge TG ↦ nearby 2 e.val.1
  let far := fun e : Edge TG ↦ nearby 6 e.val.1
  have hq : (D : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D))
  refine (packing_sum (small := near) (large := far) (k := 4) (m := 676)
    _ (touching S) ?_ nearby_center (fun _ _ ↦ nearby_double) (fun e ↦ nearby_card e.val.1)
    ?_ (by positivity) hq).trans ?_
  · intro F hf
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hf
    exact cut_touching (Finset.mem_powerset.mp ha)
  · intro F hf
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hf
    exact fun _ he ↦ four_edges hL he
  · refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast touching_card S

end PEPSProofs.AmplitudeFinitePowers
