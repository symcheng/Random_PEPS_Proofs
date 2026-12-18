import PEPSProofs.ReadoutClosedRows
import PEPSProofs.FreshSiteIntegral

/-! Split one coordinate from an actual circular Gaussian row. The two
blocks have their original product law and their squared energies add. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def seedRowColumns {n : ℕ} (x : Sample (Fin (n + 1))) : Fin (n + 1) → Sample (Fin 1) :=
  gaussianArrayColumns (reindexSample (Equiv.uniqueProd (Fin (n + 1)) (Fin 1)).symm x)

private theorem seedRowColumns_measurePreserving (n : ℕ) :
    MeasurePreserving (seedRowColumns (n := n)) (law (Fin (n + 1))) (gaussianColumnsLaw (Fin (n + 1)) 1) :=
  (gaussianArrayColumns_measurePreserving 1).comp
    (reindexSample_measurePreserving (Equiv.uniqueProd (Fin (n + 1)) (Fin 1)).symm)

private theorem coordinate_seedRowColumns {n : ℕ} (x : Sample (Fin (n + 1))) (i : Fin (n + 1)) (j : Fin 1) :
    coordinate j (seedRowColumns x i) = coordinate i x := by
  have h (y : Sample (Fin 1 × Fin (n + 1))) : coordinate j (gaussianArrayColumns y i) = coordinate (j, i) y := by
    simp only [coordinate_apply, gaussianArrayColumns]
  rw [seedRowColumns, h, coordinate_reindexSample]
  rfl

private def assembleTail {n : ℕ} (x : {i : Fin (n + 1) // i ≠ 0} → Sample (Fin 1)) : Sample (Fin n) :=
  reindexSample (Equiv.uniqueProd (Fin n) (Fin 1))
    (gaussianArrayOfColumns (fun j : Fin n ↦ x (finSuccAboveEquiv (0 : Fin (n + 1)) j)))

private theorem assembleTail_measurePreserving (n : ℕ) :
    MeasurePreserving (assembleTail (n := n)) (gaussianColumnsLaw {i : Fin (n + 1) // i ≠ 0} 1) (law (Fin n)) := by
  have h_reorder : MeasurePreserving (fun x : {i : Fin (n + 1) // i ≠ 0} → Sample (Fin 1) ↦
      (fun j : Fin n ↦ x (finSuccAboveEquiv (0 : Fin (n + 1)) j)))
      (gaussianColumnsLaw {i : Fin (n + 1) // i ≠ 0} 1) (gaussianColumnsLaw (Fin n) 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ law (Fin 1)) (finSuccAboveEquiv (0 : Fin (n + 1))).symm
  exact (reindexSample_measurePreserving (Equiv.uniqueProd (Fin n) (Fin 1))).comp
    ((gaussianArrayOfColumns_measurePreserving 1).comp h_reorder)

/-- The tail and the first coordinate of one actual Gaussian row. -/
def seedRowSplit {n : ℕ} (x : Sample (Fin (n + 1))) : Sample (Fin n) × Sample (Fin 1) :=
  let c := splitFreshVertex (A := fun _ : Fin (n + 1) ↦ Sample (Fin 1)) 0 (seedRowColumns x)
  (assembleTail c.1, c.2)

theorem seedRowSplit_measurePreserving (n : ℕ) :
    MeasurePreserving (seedRowSplit (n := n)) (law (Fin (n + 1))) ((law (Fin n)).prod (law (Fin 1))) := by
  exact ((assembleTail_measurePreserving n).prod (MeasurePreserving.id _)).comp
    ((splitFreshVertex_measurePreserving (fun _ : Fin (n + 1) ↦ law (Fin 1)) 0).comp
      (seedRowColumns_measurePreserving n))

theorem seedRowSplit_head_coordinate {n : ℕ} (x : Sample (Fin (n + 1))) (j : Fin 1) :
    coordinate j (seedRowSplit x).2 = coordinate 0 x := coordinate_seedRowColumns x 0 j

theorem seedRowSplit_tail_coordinate {n : ℕ} (x : Sample (Fin (n + 1))) (j : Fin n) :
    coordinate j (seedRowSplit x).1 = coordinate j.succ x := by
  have h (f : Fin n → Sample (Fin 1)) :
      coordinate ((0 : Fin 1), j) (gaussianArrayOfColumns f) = coordinate 0 (f j) := by
    simp only [coordinate_apply, gaussianArrayOfColumns]
  unfold seedRowSplit assembleTail
  rw [coordinate_reindexSample]
  change coordinate ((0 : Fin 1), j) (gaussianArrayOfColumns _) = _
  rw [h]
  change coordinate 0 (seedRowColumns x ((finSuccAboveEquiv (0 : Fin (n + 1)) j).val)) = _
  rw [coordinate_seedRowColumns]
  simp only [finSuccAboveEquiv_apply, Fin.succAbove_zero]

theorem seedRowSplit_energy {n : ℕ} (x : Sample (Fin (n + 1))) :
    gaussianColumnEnergy x = gaussianColumnEnergy (seedRowSplit x).1 + gaussianColumnEnergy (seedRowSplit x).2 := by
  unfold gaussianColumnEnergy
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [seedRowSplit_head_coordinate, seedRowSplit_tail_coordinate, add_comm]

end PEPSProofs.ReadoutBorn
