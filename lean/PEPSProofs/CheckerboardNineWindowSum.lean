import PEPSProofs.CheckerboardNineFaceCounts
import PEPSProofs.CheckerboardNineNeighborhood

/-! Exact sum of the independent-profile logarithmic score on the torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def logEntry (i : Fin 13) : ℝ := Real.log (argument i)

def centerLog (n β b l : ℝ) : ℝ :=
  n / 2 * logEntry 0 + b / 4 * logEntry 1 - b / 2 * logEntry 2 +
  (n + β) * logEntry 3 + (4 * β - b) / 2 * logEntry 4 + l * logEntry 5 +
  (n / 2 + β - b / 8) * logEntry 6 + l * logEntry 7 +
  n * logEntry 8 - b * logEntry 9 - n * logEntry 10 + (n / 2 - b / 8) * logEntry 11

def faceLog (e t : ℝ) : ℝ :=
  -(e / 16) * logEntry 4 - e / 64 * logEntry 6 - t / 32 * logEntry 12

theorem center_log (w : ReadoutEightWindow) :
    ((center w).map exactLog).sum =
      640000000000 * centerLog (readoutEightWindowOccupied w) (readoutEightWindowOuter w)
        (readoutEightWindowBoundary w) (readoutEightWindowLeaf w) := by
  simp only [center, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, exactLog,
    centerLog, logEntry]
  push_cast
  ring

theorem face_log (w : ReadoutEightWindow) :
    ((face w).map exactLog).sum =
      640000000000 * faceLog (readoutEightWindowOutsideEdges w) (readoutEightWindowTurn w) := by
  simp only [face, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, exactLog,
    faceLog, logEntry]
  push_cast
  ring

theorem score_split (w : ReadoutEightWindow) :
    score w = (correction w : ℝ) / 640000000000 +
      centerLog (readoutEightWindowOccupied w) (readoutEightWindowOuter w)
        (readoutEightWindowBoundary w) (readoutEightWindowLeaf w) +
      ∑ i : Fin 8, faceLog (readoutEightWindowOutsideEdges (w ∘ readoutEightWindowSymmetry i))
        (readoutEightWindowTurn (w ∘ readoutEightWindowSymmetry i)) := by
  let f i := face (w ∘ readoutEightWindowSymmetry i)
  have hs (is : List (Fin 8)) : ((is.flatMap f).map exactLog).sum =
      (is.map fun i ↦ ((f i).map exactLog).sum).sum := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
  unfold score terms
  rw [List.map_append, List.sum_append, center_log, hs, List.finRange, List.map_ofFn,
    List.sum_ofFn]
  have hf := face_log
  simp only [f, Function.comp_apply, hf, ← Finset.mul_sum]
  ring

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem sum_center_log (S : Finset TV) :
    (∑ x, centerLog (readoutEightWindowOccupied (readoutEightTorusWord S x))
      (readoutEightWindowOuter (readoutEightTorusWord S x))
      (readoutEightWindowBoundary (readoutEightTorusWord S x))
      (readoutEightWindowLeaf (readoutEightTorusWord S x))) =
      centerLog S.card (neighborhoodRing Γ S).card (supportBoundaryCount Γ S)
        (readoutEightTrueLeafCount S) := by
  have hn := sum_occupied S
  have ho := sum_outer S
  have hb := sum_boundary S
  have hl := sum_leaf S
  simp only [centerLog, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, ← Finset.mul_sum, ← Int.cast_sum, hn, ho, hb, hl, Int.cast_natCast]

theorem sum_face_log (S : Finset TV) :
    (∑ x, ∑ i : Fin 8, faceLog (readoutEightWindowOutsideEdges (oriented S i x))
      (readoutEightWindowTurn (oriented S i x))) =
      8 * faceLog (2 * ringEdges S) (-4 * readoutEightTorusEuler S) := by
  have h (i : Fin 8) : (∑ x, faceLog (readoutEightWindowOutsideEdges (oriented S i x))
      (readoutEightWindowTurn (oriented S i x))) =
      faceLog (2 * ringEdges S) (-4 * readoutEightTorusEuler S) := by
    have he := sum_outside S i
    have ht := sum_turn S i
    simp only [faceLog, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      Finset.sum_neg_distrib, he, ht, ringEdges]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

def penalty (S : Finset TV) : ℝ :=
  4 * (205355 / 10000000) * (readoutEightTorusEuler S + (isolatedHoles S).card) +
    (3003 / 10000000) * (2 * ((neighborhoodRing Γ S).card : ℝ) - supportBoundaryCount Γ S -
      ringEdges S)

theorem penalty_eq (S : Finset TV) :
    (∑ x, (correction (readoutEightTorusWord S x) : ℝ) / 640000000000) = -penalty S := by
  rw [← Finset.sum_div, ← Int.cast_sum, correction_sum, sum_hole_four, sum_outer, sum_boundary]
  have ht := sum_turn S
  have he := sum_outside S
  push_cast
  simp only [ht, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, penalty, ringEdges]
  ring

theorem score_log (S : Finset TV) :
    (∑ x, score (readoutEightTorusWord S x)) =
      centerLog S.card (neighborhoodRing Γ S).card (supportBoundaryCount Γ S) (readoutEightTrueLeafCount S) +
      8 * faceLog (2 * ringEdges S) (-4 * readoutEightTorusEuler S) - penalty S := by
  have hs := score_split
  simp only [hs, Finset.sum_add_distrib]
  rw [penalty_eq, sum_center_log]
  rw [show (∑ x, ∑ i : Fin 8, faceLog
      (readoutEightWindowOutsideEdges (readoutEightTorusWord S x ∘ readoutEightWindowSymmetry i))
      (readoutEightWindowTurn (readoutEightTorusWord S x ∘ readoutEightWindowSymmetry i))) = _
      from sum_face_log S]
  ring

def spinLog (n b : ℕ) : ℝ :=
  (n : ℝ) / 2 * Real.log (1180314 / 1000000) +
    (b : ℝ) / 4 * Real.log (1073411 / 1180314) - (b : ℝ) / 2 * Real.log 9 +
    ((n : ℝ) / 2 - (b : ℝ) / 8) * Real.log (700982 / 1000000)

def polygonLog (n b : ℕ) (χ : ℝ) : ℝ :=
  (b : ℝ) * Real.log (3695 / 10000) - χ * Real.log (75195 / 100000) -
    (n : ℝ) * Real.log (1 + (75195 / 100000) * (35118 / 1000000))

theorem shape_log (n β b e l : ℕ) (χ : ℝ) :
    centerLog n β b l + 8 * faceLog (2 * e) (-4 * χ) =
      spinLog n b + feeLog n β b e l - polygonLog n b χ - n * Real.log (976 / 1000) := by
  simp [centerLog, faceLog, logEntry, argument, spinLog, feeLog, polygonLog]
  ring

/-- Exact identity before any inequalities, valid even for disconnected supports. -/
theorem window_identity (S : Finset TV) :
    let b := supportBoundaryCount Γ S
    spinLog S.card b + feeLog S.card (neighborhoodRing Γ S).card b (ringEdges S)
        (readoutEightTrueLeafCount S) =
      polygonLog S.card b (readoutEightTorusEuler S) + S.card * Real.log (976 / 1000) +
        (∑ x, score (readoutEightTorusWord S x)) + penalty S := by
  intro b
  rw [score_log, shape_log]
  unfold b
  ring

end PEPSProofs.ReadoutBorn.CheckerboardNine
