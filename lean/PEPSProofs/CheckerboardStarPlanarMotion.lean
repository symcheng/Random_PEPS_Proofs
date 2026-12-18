import PEPSProofs.CheckerboardStarPlanarSummary
import PEPSProofs.CheckerboardStarTorusColor

/-! Normalized witness rows may use any translated or reflected square
chart that preserves the checkerboard phase. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

structure StarPlaneMotion where
  swapAxes : Bool
  reflectX : Bool
  reflectY : Bool
  shift : StarPoint

namespace StarPlaneMotion

private def reflect (reverse : Bool) (x : ℤ) : ℤ := if reverse then -x else x

def apply (m : StarPlaneMotion) (p : StarPoint) : StarPoint :=
  let q := if m.swapAxes then p.swap else p
  (reflect m.reflectX q.1 + m.shift.1, reflect m.reflectY q.2 + m.shift.2)

def unapply (m : StarPlaneMotion) (p : StarPoint) : StarPoint :=
  let q := (reflect m.reflectX (p.1 - m.shift.1), reflect m.reflectY (p.2 - m.shift.2))
  if m.swapAxes then q.swap else q

theorem leftInverse (m : StarPlaneMotion) : Function.LeftInverse m.unapply m.apply := by
  rcases m with ⟨s, a, b, u, v⟩
  rintro ⟨x, y⟩
  cases s <;> cases a <;> cases b <;> simp [unapply, apply, reflect]

theorem rightInverse (m : StarPlaneMotion) : Function.RightInverse m.unapply m.apply := by
  rcases m with ⟨s, a, b, u, v⟩
  rintro ⟨x, y⟩
  cases s <;> cases a <;> cases b <;> simp [unapply, apply, reflect]

theorem adjacent_iff (m : StarPlaneMotion) (p q : StarPoint) :
    coordinateAdjacent (m.apply p) (m.apply q) ↔ coordinateAdjacent p q := by
  rcases m with ⟨s, a, b, u, v⟩
  rcases p with ⟨x, y⟩
  rcases q with ⟨z, w⟩
  cases s <;> cases a <;> cases b <;> simp [apply, reflect, coordinateAdjacent] <;> omega

def PreservesColor (m : StarPlaneMotion) : Prop := (m.shift.1 + m.shift.2) % 2 = 0

instance (m : StarPlaneMotion) : Decidable m.PreservesColor := by
  exact inferInstanceAs (Decidable ((m.shift.1 + m.shift.2) % 2 = 0))

theorem black_eq (m : StarPlaneMotion) (h : m.PreservesColor) (centerBlack : Bool) (p : StarPoint) :
    starPlanarBlack centerBlack (m.apply p) = starPlanarBlack centerBlack p := by
  have hNeg : ∀ z : ZMod 2, -z = z := by decide +kernel
  rcases m with ⟨s, a, b, u, v⟩
  rcases p with ⟨x, y⟩
  change (u + v) % 2 = 0 at h
  have hShift : ((u + v : ℤ) : ZMod 2) = (↑(0 : ℤ) : ZMod 2) :=
    (ZMod.intCast_eq_intCast_iff' (u + v) 0 2).mpr (by simpa using h)
  simp only [Int.cast_add, Int.cast_zero] at hShift
  have cancel (i j : ZMod 2) : i + (u : ZMod 2) + (j + (v : ZMod 2)) = i + j := by
    rw [show i + (u : ZMod 2) + (j + (v : ZMod 2)) = i + j + ((u : ZMod 2) + (v : ZMod 2)) by abel,
      hShift, add_zero]
  cases s <;> cases a <;> cases b <;>
    simp [starPlanarBlack, apply, reflect, Int.cast_add, Int.cast_neg, hNeg, cancel] <;>
    simp only [add_comm]

theorem neighbors_image (m : StarPlaneMotion) (x : StarPoint) :
    (starPlanarNeighbors x).image m.apply = starPlanarNeighbors (m.apply x) := by
  ext y
  rw [Finset.mem_image, mem_starPlanarNeighbors_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (m.adjacent_iff _ _).mpr ((mem_starPlanarNeighbors_iff _ _).mp hz)
  · intro hy
    refine ⟨m.unapply y, (mem_starPlanarNeighbors_iff _ _).mpr ((m.adjacent_iff _ _).mp ?_), m.rightInverse y⟩
    rwa [m.rightInverse]

theorem near_iff (m : StarPlaneMotion) (x y : StarPoint) :
    starPlanarNearSearch (m.apply x) (m.apply y) ↔ starPlanarNearSearch x y := by
  simp only [starPlanarNearSearch_iff, starPlanarNear, m.leftInverse.injective.eq_iff, m.adjacent_iff]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨z, hx, hy⟩
    obtain ⟨w, rfl⟩ := m.rightInverse.surjective z
    exact ⟨w, (m.adjacent_iff _ _).mp hx, (m.adjacent_iff _ _).mp hy⟩
  · rintro ⟨z, hx, hy⟩
    exact ⟨m.apply z, (m.adjacent_iff _ _).mpr hx, (m.adjacent_iff _ _).mpr hy⟩

/-- Apply the inner motion first, then the outer motion. -/
def comp (outer inner : StarPlaneMotion) : StarPlaneMotion :=
  ⟨Bool.xor outer.swapAxes inner.swapAxes,
    Bool.xor outer.reflectX (if outer.swapAxes then inner.reflectY else inner.reflectX),
    Bool.xor outer.reflectY (if outer.swapAxes then inner.reflectX else inner.reflectY),
    outer.apply inner.shift⟩

theorem comp_apply (outer inner : StarPlaneMotion) (x : StarPoint) :
    (outer.comp inner).apply x = outer.apply (inner.apply x) := by
  rcases outer with ⟨s, a, b, u, v⟩
  rcases inner with ⟨t, c, d, w, z⟩
  rcases x with ⟨x, y⟩
  cases s <;> cases a <;> cases b <;> cases t <;> cases c <;> cases d <;>
    simp [comp, apply, StarPlaneMotion.reflect, Bool.xor, Prod.ext_iff] <;> omega

theorem comp_preservesColor (outer inner : StarPlaneMotion) (hOuter : outer.PreservesColor)
    (hInner : inner.PreservesColor) : (outer.comp inner).PreservesColor := by
  rcases outer with ⟨s, a, b, u, v⟩
  rcases inner with ⟨t, c, d, w, z⟩
  change (u + v) % 2 = 0 at hOuter
  change (w + z) % 2 = 0 at hInner
  cases s <;> cases a <;> cases b <;>
    simp [PreservesColor, comp, apply, StarPlaneMotion.reflect] <;> omega

/-- The inverse is a plane motion in the same representation. -/
def inverse (m : StarPlaneMotion) : StarPlaneMotion :=
  ⟨m.swapAxes, if m.swapAxes then m.reflectY else m.reflectX,
    if m.swapAxes then m.reflectX else m.reflectY, m.unapply 0⟩

theorem inverse_apply (m : StarPlaneMotion) (x : StarPoint) :
    m.inverse.apply x = m.unapply x := by
  rcases m with ⟨s, a, b, u, v⟩
  rcases x with ⟨x, y⟩
  cases s <;> cases a <;> cases b <;> simp [inverse, apply, unapply, reflect] <;> omega

theorem inverse_preservesColor (m : StarPlaneMotion) (hm : m.PreservesColor) :
    m.inverse.PreservesColor := by
  rcases m with ⟨s, a, b, u, v⟩
  change (u + v) % 2 = 0 at hm
  cases s <;> cases a <;> cases b <;> simp [PreservesColor, inverse, unapply, reflect] <;> omega

end StarPlaneMotion

namespace PlanarCutSummary

def map (s : PlanarCutSummary) (m : StarPlaneMotion) : PlanarCutSummary :=
  ⟨s.removed.image m.apply, s.selectedLegs.map m.apply⟩

theorem endpoints_map (s : PlanarCutSummary) (m : StarPlaneMotion) :
    (s.map m).endpoints = s.endpoints.image m.apply := by
  ext y
  simp [endpoints, map, Multiset.mem_map, Finset.mem_image]

theorem fresh_map (s : PlanarCutSummary) (m : StarPlaneMotion) (x : StarPoint) :
    (s.map m).fresh (m.apply x) = (s.fresh x).image m.apply := by
  simp only [fresh, map, starPlanarFresh, ← m.neighbors_image,
    Finset.image_sdiff _ _ m.leftInverse.injective]

theorem profile_map (s : PlanarCutSummary) (m : StarPlaneMotion) (x : StarPoint) :
    (s.map m).profile (m.apply x) = s.profile x := by
  simp only [profile, map, Multiset.count_map_eq_count' _ _ m.leftInverse.injective, ← m.neighbors_image,
    ← Finset.image_inter _ _ m.leftInverse.injective, Finset.card_image_of_injective _ m.leftInverse.injective]

theorem trim_map (s : PlanarCutSummary) (m : StarPlaneMotion) : (s.map m).trim = s.trim.map m := by
  have h : ((s.map m).removed.filter fun y ↦ ∃ x ∈ (s.map m).endpoints, starPlanarNearSearch x y) =
      (s.removed.filter fun y ↦ ∃ x ∈ s.endpoints, starPlanarNearSearch x y).image m.apply := by
    rw [endpoints_map]
    change (s.removed.image m.apply).filter _ = _
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro y _
    simp only [Finset.exists_mem_image, m.near_iff]
  exact congrArg (fun R ↦ PlanarCutSummary.mk R (s.selectedLegs.map m.apply)) h

theorem eraseRoot_map (s : PlanarCutSummary) (m : StarPlaneMotion) (x : StarPoint) (J : Finset StarPoint)
    (keep : Bool) : (s.map m).eraseRoot (m.apply x) (J.image m.apply) keep = (s.eraseRoot x J keep).map m := by
  simp only [eraseRoot, map, Finset.image_insert, Multiset.map_add,
    Finset.image_val_of_injOn m.leftInverse.injective.injOn]
  cases keep
  · simp
  · simp only [ite_true, Multiset.filter_map, Function.comp_def, ne_eq, m.leftInverse.injective.eq_iff]

theorem map_comp (s : PlanarCutSummary) (outer inner : StarPlaneMotion) :
    (s.map inner).map outer = s.map (outer.comp inner) := by
  have hApply : outer.apply ∘ inner.apply = (outer.comp inner).apply :=
    funext fun x ↦ (outer.comp_apply inner x).symm
  simp only [map, Finset.image_image, Multiset.map_map, hApply]

theorem map_inverse (s : PlanarCutSummary) (m : StarPlaneMotion) :
    (s.map m).map m.inverse = s := by
  have hApply : m.inverse.apply ∘ m.apply = id := by
    funext x
    exact (m.inverse_apply _).trans (m.leftInverse x)
  simp only [map, Finset.image_image, Multiset.map_map, hApply, Finset.image_id]
  cases s
  simp

end PlanarCutSummary

end PEPSProofs.ReadoutBorn.CheckerboardStar
