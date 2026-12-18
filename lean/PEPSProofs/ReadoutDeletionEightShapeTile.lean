import PEPSProofs.ReadoutDeletionEightShapeLogCheck
import PEPSProofs.ReadoutDeletionEightShapeWord

/-! The rational (2\times2) and (2\times3) tile probability laws.
The data arrays store integer masses with common denominators.
Each cached marginal is verified by summing exactly the compatible atoms. -/

namespace PEPSProofs.ReadoutBorn

/-- Completions of a row-major ternary suffix. A free digit branches into
two binary atoms, and a prescribed digit branches into just one. -/
def readoutEightTileCompletions (word bits : ℕ) : ℕ → List ℕ
  | 0 => [bits]
  | n + 1 =>
    let digit := readoutEightWordDigit (n + 1) word 0
    if digit = 2 then
      readoutEightTileCompletions word (2 * bits) n ++
        readoutEightTileCompletions word (2 * bits + 1) n
    else readoutEightTileCompletions word (2 * bits + digit) n

def readoutEightTileMarginalByAtoms (atoms : Array ℕ) (n word : ℕ) : ℕ :=
  ((readoutEightTileCompletions word 0 n).map (fun i ↦ atoms[i]!)).sum

theorem readoutEightTileAtoms_normalized :
    readoutEightTileMass22.toList.sum = readoutEightTileMassDen22 ∧
    readoutEightTileMass23.toList.sum = readoutEightTileMassDen23 := by
  decide +kernel

theorem readoutEightTileAtoms_positive :
    readoutEightTileMass22.toList.all (fun x ↦ decide (0 < x)) = true ∧
    readoutEightTileMass23.toList.all (fun x ↦ decide (0 < x)) = true := by
  decide +kernel

def readoutEightTileMarginalCheck22 (word : ℕ) : Bool :=
  decide (readoutEightTileMarginal22[word]! = readoutEightTileMarginalByAtoms readoutEightTileMass22 4 word)

def readoutEightTileMarginalCheck23 (word : ℕ) : Bool :=
  decide (readoutEightTileMarginal23[word]! = readoutEightTileMarginalByAtoms readoutEightTileMass23 6 word)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem readoutEight_tileMarginalCheck22 :
    readoutEightShapeCheckRange readoutEightTileMarginalCheck22 0 81 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem readoutEight_tileMarginalCheck23 :
    readoutEightShapeCheckRange readoutEightTileMarginalCheck23 0 729 = true := by
  decide +kernel

theorem readoutEightTileMarginal22_eq (word : ℕ) (h : word < 81) :
    readoutEightTileMarginal22[word]! = readoutEightTileMarginalByAtoms readoutEightTileMass22 4 word :=
  of_decide_eq_true (readoutEight_shapeCheckRange_sound _
    readoutEight_tileMarginalCheck22 (Nat.zero_le word) (by simpa using h))

theorem readoutEightTileMarginal23_eq (word : ℕ) (h : word < 729) :
    readoutEightTileMarginal23[word]! = readoutEightTileMarginalByAtoms readoutEightTileMass23 6 word :=
  of_decide_eq_true (readoutEight_shapeCheckRange_sound _
    readoutEight_tileMarginalCheck23 (Nat.zero_le word) (by simpa using h))

end PEPSProofs.ReadoutBorn
