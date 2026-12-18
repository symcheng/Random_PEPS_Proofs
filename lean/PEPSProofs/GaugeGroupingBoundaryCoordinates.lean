import PEPSProofs.GaugeGroupingBoundaryGeometry
import PEPSProofs.GaugeGroupingBoundaryIsometry
import TNLean.PEPS.CZXRectangleBoundary

/-! Use TNLean's clockwise perimeter to label all boundary digit registers. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

private def rectangleBoundaryClockwise (h w : ℕ) : RectangleBoundaryLeg h w → Fin (2 * w + 2 * h)
  | .inl (false, y) => ⟨2 * w + h + y.val, by have := y.isLt; omega⟩
  | .inl (true, y) => ⟨w + h - 1 - y.val, by have := y.isLt; omega⟩
  | .inr (false, x) => ⟨2 * w + h - 1 - x.val, by have := x.isLt; omega⟩
  | .inr (true, x) => ⟨x.val, by have := x.isLt; omega⟩

private theorem rectangleBoundaryClockwise_injective (h w : ℕ) :
    Function.Injective (rectangleBoundaryClockwise h w) := by
  rintro (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) he
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    cases a <;> cases b
    all_goals
      have hh := congrArg Fin.val he
      dsimp only [rectangleBoundaryClockwise] at hh
      first
      | exact False.elim (by omega)
      | have hval : i.val = j.val := by omega
        obtain rfl : i = j := Fin.ext hval
        rfl

/-- The four sides enumerate the perimeter in the order used by TNLean. -/
noncomputable def rectangleBoundaryClockwiseEquiv (h w : ℕ) :
    RectangleBoundaryLeg h w ≃ Fin (2 * w + 2 * h) :=
  Equiv.ofBijective (rectangleBoundaryClockwise h w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rectangleBoundaryClockwise_injective h w, by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega⟩)

variable {L : ℕ} [NeZero L] [Fact (2 < L)]

local instance : Fact (1 < L) := ⟨lt_trans (by decide : 1 < 2) Fact.out⟩

/-- The actual external bond corresponding to each of the four coordinate sides.
TNLean's perimeter convention handles the sides adjacent to the periodic seam. -/
noncomputable def nativeRectangleBoundaryLegEquiv (a b h w : ℕ)
    (hw : 0 < w) (hh : 0 < h) (hx : a + w ≤ L) (hy : b + h ≤ L) (hwp : w < L) (hhp : h < L) :
    RectangleBoundaryLeg h w ≃
      {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (torusContiguousRectangle a b w h) e} :=
  (rectangleBoundaryClockwiseEquiv h w).trans
    (torusRectanglePerimeterEquiv a b w h hw hh hx hy hwp hhp)

private def rectangleGridSite {a b h w : ℕ} (hx : a + w ≤ L) (hy : b + h ≤ L) :
    Fin w × Fin h ↪ {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h} where
  toFun z := ⟨((a + z.1.val : ℕ), (b + z.2.val : ℕ)), by
    have h₁ : a + z.1.val < L := by have := z.1.isLt; omega
    have h₂ : b + z.2.val < L := by have := z.2.isLt; omega
    simp only [mem_torusContiguousRectangle, ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂]
    have := z.1.isLt
    have := z.2.isLt
    omega⟩
  inj' := by
    intro x y he
    have h₁ : a + x.1.val = a + y.1.val := by
      have hh := congrArg (fun v : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h} ↦
        v.val.1.val) he
      change (((a + x.1.val : ℕ) : ZMod L)).val = (((a + y.1.val : ℕ) : ZMod L)).val at hh
      rwa [ZMod.val_natCast_of_lt (by have := x.1.isLt; omega),
        ZMod.val_natCast_of_lt (by have := y.1.isLt; omega)] at hh
    have h₂ : b + x.2.val = b + y.2.val := by
      have hh := congrArg (fun v : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h} ↦
        v.val.2.val) he
      change (((b + x.2.val : ℕ) : ZMod L)).val = (((b + y.2.val : ℕ) : ZMod L)).val at hh
      rwa [ZMod.val_natCast_of_lt (by have := x.2.isLt; omega),
        ZMod.val_natCast_of_lt (by have := y.2.isLt; omega)] at hh
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h₁)) (Fin.ext (Nat.add_left_cancel h₂))

omit [Fact (2 < L)] in
/-- Distinct boundary register digits correspond to distinct physical sites of the torus. -/
def nativeBoundaryDigitSites {a b h w s : ℕ} (hx : a + w ≤ L) (hy : b + h ≤ L)
    (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) :
    RectangleBoundaryLeg h w × Fin s ↪ {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h} :=
  (boundaryDigitSites hh hw).trans (rectangleGridSite hx hy)


omit [NeZero L] [Fact (2 < L)] in
/-- Put each digit in its designated physical register, padding other registers with zero. -/
noncomputable def boundaryDigitsSiteEmbedding {E K : Type*} {p d : ℕ} [NeZero p] (hp : 2 ≤ p)
    (site : E × Fin (Nat.clog p d) ↪ K) : (E → Fin d) ↪ (K → Fin p) where
  toFun x := Function.extend site (boundaryDigitsEmbedding E hp x) (fun _ ↦ 0)
  inj' := by
    intro x y h
    apply (boundaryDigitsEmbedding E hp).injective
    funext k
    have he := congrFun h (site k)
    change Function.extend site (boundaryDigitsEmbedding E hp x) (fun _ ↦ 0) (site k) =
      Function.extend site (boundaryDigitsEmbedding E hp y) (fun _ ↦ 0) (site k) at he
    rwa [site.injective.extend_apply, site.injective.extend_apply] at he

omit [NeZero L] [Fact (2 < L)] in
@[simp] theorem boundaryDigitsSiteEmbedding_apply_site {E K : Type*} {p d : ℕ} [NeZero p]
    (hp : 2 ≤ p) (site : E × Fin (Nat.clog p d) ↪ K) (x : E → Fin d)
    (e : E) (i : Fin (Nat.clog p d)) :
    boundaryDigitsSiteEmbedding hp site x (site (e, i)) = encodedDigits hp (x e) i := by
  exact site.injective.extend_apply (boundaryDigitsEmbedding E hp x) (fun _ ↦ 0) (e, i)

/-- The intended boundary-isometry matrix in actual boundary and physical coordinates.
Its rows are labeled by the full physical-site configurations. -/
noncomputable def nativeRectangleBoundaryDigitsMatrix {p d a b h w : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hw : 0 < w) (hh : 0 < h) (hx : a + w ≤ L) (hy : b + h ≤ L)
    (hwp : w < L) (hhp : h < L) (hdh : 4 * Nat.clog p d ≤ h) (hdw : 4 * Nat.clog p d ≤ w) :
    Matrix ((v : {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h}) → Fin p)
      ((e : {e : Edge (torusGraph L L) // IsRegionBoundaryEdge (torusContiguousRectangle a b w h) e}) →
        Fin d) ℂ :=
  Matrix.basisInclusion <|
    ((nativeRectangleBoundaryLegEquiv a b h w hw hh hx hy hwp hhp).symm.arrowCongr
      (Equiv.refl (Fin d))).toEmbedding.trans
      (boundaryDigitsSiteEmbedding hp (nativeBoundaryDigitSites hx hy hdh hdw))

/-- The embedded boundary digit registers preserve every boundary-vector norm. -/
theorem nativeRectangleBoundaryDigitsMatrix_isIsometry {p d a b h w : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hw : 0 < w) (hh : 0 < h) (hx : a + w ≤ L) (hy : b + h ≤ L)
    (hwp : w < L) (hhp : h < L) (hdh : 4 * Nat.clog p d ≤ h) (hdw : 4 * Nat.clog p d ≤ w) :
    (nativeRectangleBoundaryDigitsMatrix hp hw hh hx hy hwp hhp hdh hdw).IsIsometry :=
  Matrix.basisInclusion_isIsometry _

end PEPSProofs.GaugeGrouping
