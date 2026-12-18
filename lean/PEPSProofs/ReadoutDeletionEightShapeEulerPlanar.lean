import PEPSProofs.ReadoutDeletionEightShapeEulerLift
import PEPSProofs.ReadoutDeletionEightShapeEulerFaces

/-! Close the planar Euler input to the normalized polygon weight. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open TNLean.PEPS (TorusVertex)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem readoutEight_boxCornerVertices_card {w h : ℕ} (S : Finset (SquareLatticeVertex w h)) :
    (readoutEightBoxCornerVertices S).card = (readoutEightBoxCorners S).card := by
  classical
  let toInt : DualCorner w h ↪ ℤ × ℤ :=
    ⟨fun p ↦ (p.1.val, p.2.val), fun _ _ he ↦ Prod.ext
      (Fin.ext (Int.ofNat.inj (congrArg Prod.fst he)))
      (Fin.ext (Int.ofNat.inj (congrArg Prod.snd he)))⟩
  have hImage : (readoutEightBoxCornerVertices S).map toInt = readoutEightBoxCorners S := by
    ext p
    simp only [Finset.mem_map, readoutEightBoxCornerVertices, readoutEightBoxCorners, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, ⟨a, ha, i, rfl⟩, rfl⟩
      exact ⟨a, ha, i, Prod.ext (Nat.cast_add a.1.val i.1.val).symm (Nat.cast_add a.2.val i.2.val).symm⟩
    · rintro ⟨a, ha, i, rfl⟩
      exact ⟨readoutEightCellCorner a i, ⟨a, ha, i, rfl⟩,
        Prod.ext (Nat.cast_add a.1.val i.1.val) (Nat.cast_add a.2.val i.2.val)⟩
  rw [← hImage, Finset.card_map]

/-- Each bounded component consumes one of the square complex's bounded
faces. This is the planar Euler inequality needed in the polygon sum. -/
theorem readoutEight_planarEuler_add_holes_le {w h n : ℕ} (B : ConnectedBoxSupport w h n)
    (hw : 0 < w) (hh : 0 < h) :
    readoutEightBoxEuler B.val + connectedBoxSupportHoleCount B ≤ 1 := by
  have hF := readoutEight_boxFaces_add_corners_le_edges B.val B.property.2.1 B.property.2.2 hw hh
  have hE := readoutEight_boxSkeleton_twice_card_le B.val B.property.2.1
  rw [readoutEight_boxCornerVertices_card] at hF
  have hFR : (B.val.card : ℝ) + (connectedBoxSupportHoleCount B : ℝ) + (readoutEightBoxCorners B.val).card ≤
      ((readoutEightBoxSkeleton B.val).edgeFinset.card : ℝ) + 1 := by
    change _ + (((Nat.card (BoxEmptyComponent B.val)) - 1 : ℕ) : ℝ) + _ ≤ _
    exact_mod_cast hF
  have hER : (2 : ℝ) * (readoutEightBoxSkeleton B.val).edgeFinset.card ≤
      4 * B.val.card + supportBoundaryCount (squareLatticeGraph w h) B.val := by
    exact_mod_cast hE
  unfold readoutEightBoxEuler
  linarith only [hFR, hER]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The normalized polygon weight sum, with the seam loss on the square
torus and with no assumption on the planar Euler characteristic. -/
theorem readoutEight_polygonMass_sum_le (root : TorusVertex L L) (n : ℕ)
    {z u g : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hg : elementaryPolygonSeries z ≤ g) :
    (∑ S : RootedTorusSupport root n, readoutEightPolygonMass z u g readoutEightTorusEuler S.val) ≤
      (4 * g / u) * (contourPrefactor n * ((z ^ (-4 : ℝ) * u ^ (-2 : ℝ)) ^ ((L : ℝ)⁻¹)) ^ n) :=
  readoutEight_polygonMass_sum_le_of_planarEuler root n hz hz₁ hu hu₁ hs hg
    (fun B ↦ readoutEight_planarEuler_add_holes_le B (by omega) (by omega))

end PEPSProofs.ReadoutBorn
