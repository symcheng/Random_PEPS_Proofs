import PEPSProofs.CheckerboardEightWindowSum
import PEPSProofs.CheckerboardEightWindowLogs

/-! Integer form of the first row in checkerboard_eight_data.py. The kernel
checks the bound on the entire ternary alphabet for each of the two center colors. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

/-- Big-endian keys for row-major 3 by 2 strips. Sum the two phases y+x=c mod 2
and both axes. For the other axis transpose its 2 by 3 word into this layout.
The factor 1/16 in the score averages over two phases and eight orientations. -/
def potential0 : ℕ → ℤ
  | 0 => -904452
  | 9 => 435088
  | 13 => 10959265
  | 31 => 3200890
  | 40 => 3520484
  | 83 => 3940033
  | 85 => -4623583
  | 109 => -7587956
  | 110 => 11622796
  | 111 => 6721375
  | 118 => 5877396
  | 136 => -4988652
  | 222 => 452226
  | 255 => 8167265
  | 258 => 3974167
  | 261 => -1000233
  | 263 => -2809138
  | 264 => -2356912
  | 269 => -2356912
  | 273 => 7703955
  | 274 => 4364463
  | 282 => 1163572
  | 328 => -6963268
  | 330 => -7206278
  | 337 => 10314962
  | 339 => 16491904
  | 352 => -4322072
  | 353 => -7199194
  | 486 => 452226
  | 487 => 3035581
  | 495 => -3758011
  | 501 => -4193099
  | 506 => -452226
  | 546 => 452226
  | 548 => 452226
  | 648 => -1808905
  | 652 => -5849600
  | 656 => 11274493
  | 702 => 452226
  | _ => 0

def potential1 : ℕ → ℤ
  | 3 => -4392260
  | 12 => -2127164
  | 18 => -452226
  | 20 => -904452
  | 24 => -452226
  | 28 => -8602353
  | 37 => -1163572
  | 39 => -5877396
  | 54 => 452226
  | 85 => 3092304
  | 87 => -4532405
  | 96 => -3844252
  | 111 => -14270534
  | 112 => -18691443
  | 120 => -6926584
  | 121 => -4684057
  | 163 => -1035114
  | 164 => -1356679
  | 170 => -21192307
  | 216 => 452226
  | 217 => 2356912
  | 261 => -2809138
  | 263 => -2809138
  | 267 => -2356912
  | 269 => -2356912
  | 270 => -6956787
  | 272 => -12489426
  | 273 => -6312484
  | 274 => -16627446
  | 283 => -9397881
  | 324 => 5849600
  | 337 => 9944868
  | 364 => -3520484
  | 486 => -1356679
  | 490 => 6301826
  | 492 => -452226
  | 501 => -14320695
  | 540 => 904452
  | 546 => 452226
  | 548 => 452226
  | 649 => 8375572
  | 651 => -4392260
  | 702 => 452226
  | _ => 0

def potential (c : Fin 2) : ℕ → ℤ := if c = 0 then potential0 else potential1

/-- The nonlogarithmic part in units of 1/(32 * 10^7). -/
def constantPart (c : Fin 2) (w : ReadoutEightWindow) : ℤ :=
  let n := readoutEightWindowOccupied w
  let b := readoutEightWindowBoundary w
  let l := tip w
  32 * (154838 * n + spin c (localDegree w) * n +
    (910557 + 139423 * allowed c) * (inside w - l) - 226113 * (2 * n - l) -
    4 * 450079 * readoutEightWindowHoleFour w) +
  16 * (233606 - 226113) * b - 2 * 226113 * outside w + 4 * 450079 * turn w +
  2 * orbit (difference potential c) w

/-- For the last two terms the sign of the total turn determines the endpoint. -/
def logTerms (c : Fin 2) (w : ReadoutEightWindow) : List LogTerm :=
  let n := readoutEightWindowOccupied w
  let o := readoutEightWindowOuter w
  let b := readoutEightWindowBoundary w
  let t := turn w
  [(-160000000 * b, 0), (160000000 * tip w, if c = 0 then 1 else 2),
   (-32 * 883175 * (n + o), 3), (-32 * 268455 * n, if c = 0 then 4 else 6),
   (-32 * 268455 * o, if c = 0 then 5 else 7), (32 * 5333746 * n, 8),
   (32 * 3514624 * n, 9), (-32 * 8848370 * b, 10), (-5333746 * t, 4), (-3514624 * t, 11)]

def upper (c : Fin 2) (w : ReadoutEightWindow) : ℤ :=
  10000000000 * constantPart c w + ((logTerms c w).map rounded).sum

def windowTest (c : Fin 2) (code : ℕ) : Bool :=
  let w : ReadoutEightWindow := readoutEightWordDecode code
  !(readoutEightWindowValid w) || decide (upper c w ≤ 3200000000000)

theorem potential_free (c : Fin 2) : potential c 728 = 0 := by
  fin_cases c <;> rfl

def CheckedWindows : Prop := ∀ (c : Fin 2) (code : ℕ), code < 19683 → windowTest c code = true

theorem upper_bound (h : CheckedWindows) (c : Fin 2) (w : ReadoutEightWindow)
    (hw : readoutEightWindowValid w = true) : upper c w ≤ 3200000000000 := by
  let k := readoutEightWordCode w
  have ht := h c k.val k.isLt
  have hd : readoutEightWordDecode k.val = w := funext (readoutEight_wordDecode_code w)
  simpa only [windowTest, hd, hw, Bool.not_true, Bool.false_or, decide_eq_true_eq] using ht

theorem checked_of_batches (hb : ∀ (c : Fin 2) (i : Fin 39),
    readoutEightShapeCheckRange (windowTest c) (512 * i.val) 512 = true) : CheckedWindows := by
  intro c k hk
  have hi : k / 512 < 39 := by omega
  have h : readoutEightShapeCheckRange (windowTest c) (512 * (k / 512)) 512 = true :=
    hb c ⟨k / 512, hi⟩
  exact readoutEight_shapeCheckRange_sound (windowTest c) h (by omega) (by omega)

end PEPSProofs.ReadoutBorn.CheckerboardEight
