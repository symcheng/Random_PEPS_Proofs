import PEPSProofs.ReadoutContourCountBoxFill
import PEPSProofs.ReadoutContourCountHoleAnchor
import PEPSProofs.ReadoutContourCountHoleRanks
import PEPSProofs.ReadoutContourCountWeightedBox

/-! The anchor immediately to the left of a hole's first cell determines
the translation of its relative contour word. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

abbrev RelativeBoxPolygon := Σ n : ℕ, PolygonWord n

def BoxPolygonCode.relative (c : BoxPolygonCode w h) : RelativeBoxPolygon :=
  ⟨c.halfPerimeterExcess, c.word, c.valid⟩

theorem BoxPolygonCode.eq_of_origin_relative {c d : BoxPolygonCode w h}
    (ho : c.origin = d.origin) (hr : c.relative = d.relative) : c = d := by
  obtain ⟨o, n, u, hu⟩ := c
  obtain ⟨p, k, v, hv⟩ := d
  dsimp at ho
  subst p
  injection hr with hnk hWord
  change n = k at hnk
  subst k
  have he : u = v := congrArg Subtype.val (eq_of_heq hWord)
  subst v
  rfl

def BoxPolygonCode.startsNextTo (c : BoxPolygonCode w h) (a : SquareLatticeVertex w h) : Prop :=
  c.origin.1.val = a.1.val + 1 ∧ c.origin.2.val = a.2.val

private theorem origin_eq_of_startsNextTo {c d : BoxPolygonCode w h} {a : SquareLatticeVertex w h}
    (hc : c.startsNextTo a) (hd : d.startsNextTo a) : c.origin = d.origin :=
  Prod.ext (Fin.ext (hc.1.trans hd.1.symm)) (Fin.ext (hc.2.trans hd.2.symm))

/-- Reconstruct a region from its relative contour word and its anchor.
The particular value of an unrealizable pair is irrelevant. -/
noncomputable def placeRelativeBoxPolygon (encode : SimpleBoxRegion w h → BoxPolygonCode w h)
    (a : Lex (SquareLatticeVertex w h)) (word : RelativeBoxPolygon) : Finset (Lex (SquareLatticeVertex w h)) := by
  classical
  exact if h : ∃ R : SimpleBoxRegion w h, (encode R).startsNextTo (ofLex a) ∧ (encode R).relative = word then
    h.choose.val.map toLex.toEmbedding else ∅

theorem placeRelativeBoxPolygon_eq (encode : SimpleBoxRegion w h → BoxPolygonCode w h)
    (hi : Function.Injective encode) (R : SimpleBoxRegion w h) (a : SquareLatticeVertex w h)
    (ha : (encode R).startsNextTo a) :
    placeRelativeBoxPolygon encode (toLex a) (encode R).relative = R.val.map toLex.toEmbedding := by
  classical
  unfold placeRelativeBoxPolygon
  change (if hExists : ∃ T : SimpleBoxRegion w h, (encode T).startsNextTo a ∧
    (encode T).relative = (encode R).relative then hExists.choose.val.map toLex.toEmbedding else ∅) =
    R.val.map toLex.toEmbedding
  have hExists : ∃ T : SimpleBoxRegion w h, (encode T).startsNextTo a ∧ (encode T).relative = (encode R).relative :=
    ⟨R, ha, rfl⟩
  rw [dite_eq_left hExists]
  have hCode := BoxPolygonCode.eq_of_origin_relative
    (origin_eq_of_startsNextTo hExists.choose_spec.1 ha) hExists.choose_spec.2
  rw [hi hCode]

/-- Each actual bounded hole has a first cell adjacent to a unique
occupied cell immediately on its left. -/
theorem holeCode_startsNextTo (S : Finset (SquareLatticeVertex w h))
    (E C : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent)
    (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E) (hCE : C ≠ E)
    (H : SimpleBoxRegion w h) (hH : (H.val : Set (SquareLatticeVertex w h)) = complementaryRegion C)
    (code : BoxPolygonCode w h)
    (hOrigin : ∃ v ∈ H.val, (∀ u ∈ H.val, toLex v ≤ toLex u) ∧ code.origin = cellLowerCorner v) :
    ∃ a ∈ S, code.startsNextTo a ∧ ∀ u ∈ H.val, toLex a < toLex u := by
  have hPos (x : C) : 0 < x.val.val.1.val := by
    by_contra! hn
    have hz := Nat.eq_zero_of_le_zero hn
    obtain ⟨y, hy, he⟩ := hFrame x.val.val (Or.inl hz)
    have hxy : y = x.val := Subtype.ext he
    subst y
    exact hCE (ConnectedComponent.eq_of_common_vertex x.property hy)
  obtain ⟨x, hx, a, ha, hstep, hy, hlt⟩ := exists_occupied_left_anchor S C hPos
  obtain ⟨v, hv, hFirst, hCorner⟩ := hOrigin
  have hxH : x.val.val ∈ H.val := by
    change x.val.val ∈ (H.val : Set (SquareLatticeVertex w h))
    rw [hH]
    exact ⟨x.val, x.property, rfl⟩
  have hvC : v ∈ complementaryRegion C := by rw [← hH]; exact hv
  obtain ⟨u, hu, rfl⟩ := hvC
  have hEq : x.val.val = u.val := toLex.injective (le_antisymm (hx ⟨u, hu⟩) (hFirst _ hxH))
  rw [← hEq] at hCorner
  refine ⟨a, ha, ⟨?_, ?_⟩, fun z hz ↦ hlt.trans_le (hEq ▸ hFirst z hz)⟩
  · exact (congrArg (fun p : DualCorner w h ↦ p.1.val) hCorner).trans hstep.symm
  · exact (congrArg (fun p : DualCorner w h ↦ p.2.val) hCorner).trans (congrArg Fin.val hy).symm

end PEPSProofs.ReadoutBorn
