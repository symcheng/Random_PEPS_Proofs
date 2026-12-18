import PEPSProofs.GaugeGroupingDigits
import Mathlib.Data.Fin.Tuple.Basic

/-! Checkerboard digit locations for the perimeter of the reference rectangle. -/

namespace PEPSProofs.GaugeGrouping

/-- Near and far sides of both coordinate axes, with a boundary index along each side. -/
abbrev RectangleBoundaryLeg (h w : ℕ) := (Bool × Fin h) ⊕ (Bool × Fin w)

/-- The first emission occurs at depth zero or one according to the boundary site's color. -/
def checkerboardDigitOffset (start transverse : ℕ) (color : Fin 2) : ℕ :=
  if (start + transverse) % 2 = color.val then 0 else 1

theorem checkerboardDigitOffset_le_one (start transverse : ℕ) (color : Fin 2) :
    checkerboardDigitOffset start transverse color ≤ 1 := by
  unfold checkerboardDigitOffset
  split <;> omega

/-- Every path has one emission in each consecutive pair of inward sites. -/
def checkerboardDigitDepth {s : ℕ} (start transverse : ℕ) (color : Fin 2) (k : Fin s) :
    Fin (2 * s) :=
  ⟨2 * k.val + checkerboardDigitOffset start transverse color, by
    have ho := checkerboardDigitOffset_le_one start transverse color
    have hk := k.isLt
    omega⟩

/-- Locate the digit of a path directed inward from either end of its axis. -/
def checkerboardDigitCoordinate {n s : ℕ} (hn : 4 * s ≤ n)
    (far : Bool) (transverse : ℕ) (color : Fin 2) (k : Fin s) : Fin n :=
  let start := if far then n - 1 else 0
  let q := checkerboardDigitDepth start transverse color k
  ⟨if far then n - 1 - q.val else q.val, by
    have hq := q.isLt
    cases far <;> simp <;> omega⟩

theorem checkerboardDigitCoordinate_color {n s : ℕ} (hn : 4 * s ≤ n)
    (far : Bool) (transverse : ℕ) (color : Fin 2) (k : Fin s) :
    ((checkerboardDigitCoordinate hn far transverse color k).val + transverse) % 2 = color.val := by
  have hc := color.isLt
  have hk := k.isLt
  cases far <;> unfold checkerboardDigitCoordinate checkerboardDigitDepth checkerboardDigitOffset <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add] <;>
    split <;> rename_i h <;> omega

theorem checkerboardDigitCoordinate_injective {n s : ℕ} (hn : 4 * s ≤ n)
    (transverse : ℕ) (color : Fin 2) :
    Function.Injective (fun q : Bool × Fin s ↦
      checkerboardDigitCoordinate hn q.1 transverse color q.2) := by
  intro ⟨a, i⟩ ⟨b, j⟩ h
  have hx := congrArg Fin.val h
  change (checkerboardDigitCoordinate hn a transverse color i).val =
    (checkerboardDigitCoordinate hn b transverse color j).val at hx
  have hi := i.isLt
  have hj := j.isLt
  have hnear := checkerboardDigitOffset_le_one 0 transverse color
  have hfar := checkerboardDigitOffset_le_one (n - 1) transverse color
  cases a <;> cases b <;>
    simp only [checkerboardDigitCoordinate, checkerboardDigitDepth, Bool.false_eq_true,
      ite_false, ite_true] at hx
  · have hval : i.val = j.val := by omega
    exact Prod.ext rfl (Fin.ext hval)
  · omega
  · omega
  · have hval : i.val = j.val := by omega
    exact Prod.ext rfl (Fin.ext hval)

private def boundaryDigitSite {h w s : ℕ} (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) :
    RectangleBoundaryLeg h w × Fin s → Fin w × Fin h
  | (.inl (far, y), k) => (checkerboardDigitCoordinate hw far y.val 1 k, y)
  | (.inr (far, x), k) => (x, checkerboardDigitCoordinate hh far x.val 0 k)

/-- Every boundary leg stores its digits on distinct actual rectangle sites.
At a crossing the vertical path emits on even squares and the horizontal path on odd squares. -/
def boundaryDigitSites {h w s : ℕ} (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) :
    RectangleBoundaryLeg h w × Fin s ↪ Fin w × Fin h where
  toFun := boundaryDigitSite hh hw
  inj' := by
    rintro ⟨⟨a, y⟩ | ⟨a, x⟩, i⟩ ⟨⟨b, y'⟩ | ⟨b, x'⟩, j⟩ he
    · have hy : y = y' := congrArg Prod.snd he
      subst y'
      have hi : (a, i) = (b, j) :=
        checkerboardDigitCoordinate_injective hw y.val 1 (congrArg Prod.fst he)
      obtain rfl : a = b := congrArg Prod.fst hi
      obtain rfl : i = j := congrArg Prod.snd hi
      rfl
    · have hx : checkerboardDigitCoordinate hw a y.val 1 i = x' := congrArg Prod.fst he
      have hy : y = checkerboardDigitCoordinate hh b x'.val 0 j := congrArg Prod.snd he
      have h₁ := checkerboardDigitCoordinate_color hw a y.val 1 i
      have h₀ := checkerboardDigitCoordinate_color hh b x'.val 0 j
      rw [hx, hy] at h₁
      omega
    · have hx : checkerboardDigitCoordinate hw b y'.val 1 j = x := congrArg Prod.fst he.symm
      have hy : y' = checkerboardDigitCoordinate hh a x.val 0 i := congrArg Prod.snd he.symm
      have h₁ := checkerboardDigitCoordinate_color hw b y'.val 1 j
      have h₀ := checkerboardDigitCoordinate_color hh a x.val 0 i
      rw [hx, hy] at h₁
      omega
    · have hx : x = x' := congrArg Prod.fst he
      subst x'
      have hi : (a, i) = (b, j) :=
        checkerboardDigitCoordinate_injective hh x.val 0 (congrArg Prod.snd he)
      obtain rfl : a = b := congrArg Prod.fst hi
      obtain rfl : i = j := congrArg Prod.snd hi
      rfl

end PEPSProofs.GaugeGrouping
