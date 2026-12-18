import PEPSProofs.CheckerboardStarTorusGeometry
import PEPSProofs.CheckerboardSevenSupportGeometry

/-! The canonical star chart preserves the checkerboard coloring,
including when the star crosses an even torus seam. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- The planar checkerboard coloring with the assigned center color. -/
def starPlanarBlack (centerBlack : Bool) (p : ℤ × ℤ) : Bool :=
  if (p.1 : ZMod 2) + (p.2 : ZMod 2) = 0 then centerBlack else !centerBlack

private theorem starQuarterTurn_parity (turns : Fin 4) (p : ℤ × ℤ) :
    ((starQuarterTurn turns p).1 : ZMod 2) + ((starQuarterTurn turns p).2 : ZMod 2) =
      (p.1 : ZMod 2) + (p.2 : ZMod 2) := by
  have hNeg : ∀ x : ZMod 2, -x = x := by decide +kernel
  rcases p with ⟨x,y⟩
  fin_cases turns <;> simp [starQuarterTurn, Int.cast_neg, hNeg, add_comm]

/-- A torus chart preserves the planar checkerboard coloring whose phase
is chosen by the actual color of the center. -/
theorem starTorusChart_black {L : ℕ} (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L)
    (turns : Fin 4) (p : ℤ × ℤ) :
    checkerboardSevenBlack hEven phase (starTorusChart root turns p) =
      starPlanarBlack (checkerboardSevenBlack hEven phase root) p := by
  let f := ZMod.castHom hEven (ZMod 2)
  have hChart : f ((starTorusChart root turns p).1 + (starTorusChart root turns p).2) =
      f (root.1 + root.2) + ((p.1 : ZMod 2) + (p.2 : ZMod 2)) := by
    rw [← starQuarterTurn_parity turns p]
    simp only [starTorusChart, torusOffset, map_add, map_intCast]
    ring
  have hFlip :
      ∀ x d t : ZMod 2, decide (x + d = t) = if d = 0 then decide (x = t) else !(decide (x = t)) := by
    decide +kernel
  change decide (f ((starTorusChart root turns p).1 + (starTorusChart root turns p).2) = phase) = _
  rw [hChart]
  exact hFlip _ _ _

theorem starPlanarBlack_spoke (centerBlack : Bool) (i : Fin 4) :
    starPlanarBlack centerBlack (starSpoke i) = !centerBlack := by
  cases centerBlack <;> fin_cases i <;> decide +kernel

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- Isolated actual torus cuts have the canonical oriented geometry and
the receiver color indexing the eight entries of the star table. -/
theorem starTorus_cut_colored_classify (hL : 3 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut (torusGraph L L)) (root : TorusVertex L L) (hRoot : c.removed = {root})
    (hNe : c.selected.Nonempty) (hCard : c.selected.card ≤ 3) :
    ∃ shape turns : Fin 4,
      c.removed = {starTorusChart root turns 0} ∧
      c.selected = (starRepresentativeEdges shape).image
        (fun e ↦ (starTorusChart root turns e.1, starTorusChart root turns e.2)) ∧
      c.selected.card = starArity shape ∧
      ∀ e ∈ c.selected, checkerboardSevenBlack hEven phase e.1 = !(checkerboardSevenBlack hEven phase root) := by
  obtain ⟨shape,turns,hRemoved,hSelected,hArity⟩ := starTorus_cut_classify hL c root hRoot hNe hCard
  refine ⟨shape,turns,hRemoved,hSelected,hArity,?_⟩
  intro e he
  rw [hSelected] at he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  exact (starTorusChart_black hEven phase root turns (starSpoke i)).trans
    (starPlanarBlack_spoke _ _)

end PEPSProofs.ReadoutBorn.CheckerboardStar
