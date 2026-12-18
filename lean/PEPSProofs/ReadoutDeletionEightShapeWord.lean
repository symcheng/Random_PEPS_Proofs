import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! The row-major ternary words used by the (D=6) window certificate.
The packed representation uses the usual big-endian order. -/

namespace PEPSProofs.ReadoutBorn

def readoutEightWordValue {n : ℕ} (word : Fin n → Fin 3) : ℕ :=
  Nat.ofDigits 3 (List.ofFn fun i : Fin n ↦ (word i.rev).val)

theorem readoutEightWordValue_lt {n : ℕ} (word : Fin n → Fin 3) :
    readoutEightWordValue word < 3 ^ n := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3)
    (l := List.ofFn fun i : Fin n ↦ (word i.rev).val) (by
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact (word i.rev).isLt)
  simpa only [readoutEightWordValue, List.length_ofFn] using h

def readoutEightWordCode {n : ℕ} (word : Fin n → Fin 3) : Fin (3 ^ n) :=
  ⟨readoutEightWordValue word, readoutEightWordValue_lt word⟩

def readoutEightWordDigit (n code index : ℕ) : ℕ :=
  code / 3 ^ (n - 1 - index) % 3

def readoutEightWordDecode {n : ℕ} (code : ℕ) (i : Fin n) : Fin 3 :=
  ⟨readoutEightWordDigit n code i.val, Nat.mod_lt _ (by decide)⟩

theorem readoutEight_wordDecode_code {n : ℕ} (word : Fin n → Fin 3) (i : Fin n) :
    readoutEightWordDecode (readoutEightWordCode word).val i = word i := by
  apply Fin.ext
  let digits := List.ofFn fun j : Fin n ↦ (word j.rev).val
  have hsmall : ∀ d ∈ digits, d < 3 := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact (word j.rev).isLt
  have hi : n - 1 - i.val < digits.length := by simp [digits]; omega
  have hrev : (⟨n - 1 - i.val, by omega⟩ : Fin n).rev = i := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have hhead : (digits.drop (n - 1 - i.val)).head! = (word i).val := by
    apply List.head!_of_head?
    rw [List.head?_drop, List.getElem?_eq_getElem hi]
    simp only [digits, List.getElem_ofFn, hrev]
  change Nat.ofDigits 3 digits / 3 ^ (n - 1 - i.val) % 3 = (word i).val
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) digits hsmall,
    Nat.ofDigits_mod_eq_head!, hhead, Nat.mod_eq_of_lt (word i).isLt]

/-- The twelve nearest-neighbor bonds of the three-by-three square. -/
def readoutEightWindowBonds : List (Fin 9 × Fin 9) :=
  [(0,1), (1,2), (3,4), (4,5), (6,7), (7,8),
   (0,3), (1,4), (2,5), (3,6), (4,7), (5,8)]

/-- The neighbors of the center, in row-major coordinates. -/
def readoutEightWindowSides : List (Fin 9) := [1, 3, 5, 7]

/-- Occupied squares have color 1, the exterior ring 0, and the free
squares 2. Nonfree centers have an occupied neighbor. -/
def readoutEightWindowValid (word : Fin 9 → Fin 3) : Bool :=
  !(readoutEightWindowBonds.any fun (i,j) ↦
    (word i == 1 && word j == 2) || (word i == 2 && word j == 1)) &&
  (word 4 == 2 || readoutEightWindowSides.any (fun i ↦ word i == 1))

def readoutEightWindowFree (word : Fin 9 → Fin 3) : Bool :=
  (List.finRange 9).all fun i ↦ word i == 2

/-- The orientations and reflections of the nine positions. Averaging all
eight maps counts each distinct member of an orbit with equal weight. -/
def readoutEightWindowSymmetry : Fin 8 → Fin 9 → Fin 9 :=
  ![![0,1,2,3,4,5,6,7,8], ![2,1,0,5,4,3,8,7,6],
    ![6,7,8,3,4,5,0,1,2], ![8,7,6,5,4,3,2,1,0],
    ![0,3,6,1,4,7,2,5,8], ![6,3,0,7,4,1,8,5,2],
    ![2,5,8,1,4,7,0,3,6], ![8,5,2,7,4,1,6,3,0]]

end PEPSProofs.ReadoutBorn
