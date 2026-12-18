import PEPSProofs.CheckerboardNineStrips
import PEPSProofs.BiasConstantDirections

/-! Identify the oriented faces with translates of one fixed face on the torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex)
open PEPSProofs.BiasConstant (east north)

/-- The two face statistics in row-major order. Entries outside the face do not contribute. -/
def faceStats (a b c d : Fin 3) : ℤ × ℤ :=
  let w : ReadoutEightWindow := ![a,b,2,c,d,2,2,2,2]
  (readoutEightWindowTurn w, readoutEightWindowOutsideEdges w)

def faceOrder : Fin 8 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0],
    ![0,2,1,3], ![2,0,3,1], ![1,3,0,2], ![3,1,2,0]]

def faceAnchor (i : Fin 8) : ℤ × ℤ :=
  readoutEightWindowPosition (![0,1,3,4,0,3,1,4] i)

def cornerOffset : Fin 4 → ℤ × ℤ :=
  ![(0,0),(1,0),(0,1),(1,1)]

theorem face_offsets (i : Fin 8) (j : Fin 4) :
    readoutEightWindowPosition (readoutEightWindowSymmetry i (![0,1,3,4] j)) =
      faceAnchor i + cornerOffset (faceOrder i j) := by
  revert i j
  decide

theorem face_symmetries (a b c d : Fin 3) :
    faceStats b a d c = faceStats a b c d ∧
    faceStats c d a b = faceStats a b c d ∧
    faceStats a c b d = faceStats a b c d := by
  revert a b c d
  decide

theorem face_invariant (q : Fin 4 → Fin 3) (i : Fin 8) :
    faceStats (q (faceOrder i 0)) (q (faceOrder i 1)) (q (faceOrder i 2)) (q (faceOrder i 3)) =
      faceStats (q 0) (q 1) (q 2) (q 3) := by
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  obtain ⟨h, v, t⟩ := face_symmetries a b c d
  obtain ⟨h', v', _⟩ := face_symmetries a c b d
  fin_cases i
  · rfl
  · exact h
  · exact v
  · exact (face_symmetries c d a b).1.trans v
  · exact t
  · exact h'.trans t
  · exact v'.trans t
  · exact (face_symmetries b d a c).1.trans (v'.trans t)

theorem face_stats_eq (w : ReadoutEightWindow) :
    (readoutEightWindowTurn w, readoutEightWindowOutsideEdges w) =
      faceStats (w 0) (w 1) (w 3) (w 4) := by
  rfl

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L

def faceColors (S : Finset TV) (x : TV) (j : Fin 4) : Fin 3 :=
  readoutEightTorusColor S (x + readoutEightTorusOffset (cornerOffset j))

theorem face_entry (S : Finset TV) (i : Fin 8) (x : TV) (j : Fin 4) :
    oriented S i x (![0,1,3,4] j) =
      faceColors S (x + readoutEightTorusOffset (faceAnchor i)) (faceOrder i j) := by
  simp only [oriented, Function.comp_apply, faceColors, readoutEightTorusWord,
    readoutEightTorusWindowVertex, face_offsets, add_assoc]
  congr 2
  ext <;> simp [readoutEightTorusOffset]

def squareStats (S : Finset TV) (x : TV) : ℤ × ℤ :=
  let c := readoutEightTorusColor S
  faceStats (c x) (c (east x)) (c (north x)) (c (east (north x)))

theorem square_eq (S : Finset TV) (x : TV) :
    faceStats (faceColors S x 0) (faceColors S x 1) (faceColors S x 2) (faceColors S x 3) =
      squareStats S x := by
  unfold squareStats faceColors
  dsimp only
  congr 2 <;> ext <;> simp [cornerOffset, readoutEightTorusOffset, east, north]

theorem oriented_square (S : Finset TV) (i : Fin 8) (x : TV) :
    (readoutEightWindowTurn (oriented S i x), readoutEightWindowOutsideEdges (oriented S i x)) =
      squareStats S (x + readoutEightTorusOffset (faceAnchor i)) := by
  rw [face_stats_eq, ← square_eq]
  refine Eq.trans ?_ (face_invariant _ i)
  congr 1
  · exact face_entry S i x 0
  · exact face_entry S i x 1
  · exact face_entry S i x 2
  · exact face_entry S i x 3

theorem sum_oriented (S : Finset TV) (i : Fin 8) (f : ℤ × ℤ → ℝ) :
    (∑ x, f (readoutEightWindowTurn (oriented S i x),
      readoutEightWindowOutsideEdges (oriented S i x))) = ∑ x, f (squareStats S x) := by
  have h := oriented_square S i
  simp only [h]
  exact Equiv.sum_comp (Equiv.addRight (readoutEightTorusOffset (L := L) (faceAnchor i)))
    (fun x ↦ f (squareStats S x))

end PEPSProofs.ReadoutBorn.CheckerboardNine
