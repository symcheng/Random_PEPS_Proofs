import PEPSProofs.ReadoutDeletionEightShapeContour

/-! Corner counting across the sparse lift for the normalized polygon law.
Unpacking the box coordinates gives an actual surjection on corners. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def cornerStep (i : Fin 2 × Fin 2) : ℤ × ℤ := (i.1.val, i.2.val)

private def boxCell {w h : ℕ} (x : SquareLatticeVertex w h) : ℤ × ℤ := (x.1.val, x.2.val)

/-- Corners incident to at least one occupied box square. -/
def readoutEightBoxCorners {w h : ℕ} (B : Finset (SquareLatticeVertex w h)) : Finset (ℤ × ℤ) :=
  B.biUnion fun a ↦ Finset.univ.image fun i ↦ boxCell a + cornerStep i

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Corners incident to at least one occupied torus square. -/
def readoutEightTorusCorners (S : Finset (TorusVertex L L)) : Finset (TorusVertex L L) :=
  S.biUnion fun a ↦ Finset.univ.image fun i ↦ a + integerTorusProjection (cornerStep i)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem integerTorusProjection_add (a b : ℤ × ℤ) :
    (integerTorusProjection (a + b) : TorusVertex L L) =
      integerTorusProjection a + integerTorusProjection b := by
  ext <;> simp [integerTorusProjection]

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- Coincident planar corners may project to the same torus corner, and
every torus corner has a preimage incident to its lifted occupied cell. -/
theorem readoutEight_cornerCount_le_of_coordinateLift {n : ℕ}
    (root : TorusVertex L L) (S : Finset (TorusVertex L L))
    (B : Finset (SquareLatticeVertex (2 * n + 1) (2 * n + 1)))
    (f : S → ℤ × ℤ) (lift : S ≃ B)
    (hf : ∀ a, integerTorusProjection (f a) = a.val)
    (hCoords : ∀ a, unpackPlanarBox (root.1.val, root.2.val) n (lift a).val = f a) :
    (readoutEightTorusCorners S).card ≤ (readoutEightBoxCorners B).card := by
  classical
  let shift : ℤ × ℤ := ((root.1.val : ℤ) - n, (root.2.val : ℤ) - n)
  let proj (p : ℤ × ℤ) : TorusVertex L L := integerTorusProjection (p + shift)
  have hSub : readoutEightTorusCorners S ⊆ (readoutEightBoxCorners B).image proj := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    let b := lift ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨boxCell b.val + cornerStep j, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr
        ⟨b.val, b.property, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    · have hCell : boxCell b.val + shift = f ⟨a, ha⟩ := by
        rw [← hCoords ⟨a, ha⟩]
        apply Prod.ext <;> simp [boxCell, shift, b, unpackPlanarBox, sub_eq_add_neg, add_assoc]
      change integerTorusProjection (boxCell b.val + cornerStep j + shift) =
        a + integerTorusProjection (cornerStep j)
      rw [add_right_comm (boxCell b.val), hCell, integerTorusProjection_add, hf]
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- Euler characteristic in the vertex, occupied-cell and outward-edge
notation of the shape score. A square complex has (2n+b/2) edges. -/
def readoutEightTorusEuler (S : Finset (TorusVertex L L)) : ℝ :=
  (readoutEightTorusCorners S).card - (S.card : ℝ) - (supportBoundaryCount (torusGraph L L) S : ℝ) / 2

def readoutEightBoxEuler {w h : ℕ} (B : Finset (SquareLatticeVertex w h)) : ℝ :=
  (readoutEightBoxCorners B).card - (B.card : ℝ) - (supportBoundaryCount (squareLatticeGraph w h) B : ℝ) / 2

/-- The only Euler loss from the actual sparse lift is half its perimeter
loss. The planar Euler bound can then be applied to its bounded holes. -/
theorem readoutEight_eulerHole_le_of_planarEuler {n : ℕ} {root : TorusVertex L L}
    (S : RootedTorusSupport root n) (B : ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n)
    (f : S.val → ℤ × ℤ) (lift : S.val ≃ B.val)
    (hf : ∀ a, integerTorusProjection (f a) = a.val)
    (hLost : (lostIntegerLiftEdges S.val f).card * L ≤ 2 * n)
    (hCoords : ∀ a, unpackPlanarBox (root.1.val, root.2.val) n (lift a).val = f a)
    (hAdj : ∀ a b, (squareLatticeGraph (2 * n + 1) (2 * n + 1)).Adj
      (lift a).val (lift b).val ↔ integerSquareGraph.Adj (f a) (f b))
    (hPlanar : readoutEightBoxEuler B.val + connectedBoxSupportHoleCount B ≤ 1) :
    readoutEightTorusEuler S.val + connectedBoxSupportHoleCount B ≤ 1 + 2 * (n : ℝ) / L := by
  have hV : ((readoutEightTorusCorners S.val).card : ℝ) ≤ (readoutEightBoxCorners B.val).card := by
    exact_mod_cast readoutEight_cornerCount_le_of_coordinateLift root S.val B.val f lift hf hCoords
  have hB : ((supportBoundaryCount (squareLatticeGraph (2 * n + 1) (2 * n + 1)) B.val : ℕ) : ℝ) ≤
      (supportBoundaryCount (torusGraph L L) S.val : ℝ) + 2 * ((lostIntegerLiftEdges S.val f).card : ℝ) := by
    exact_mod_cast boxPerimeter_charge_of_sparse_lift S.val B.val B.property.2.1 f lift hf hAdj
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hLost' : ((lostIntegerLiftEdges S.val f).card : ℝ) ≤ 2 * (n : ℝ) / L :=
    (le_div_iff₀ hL).2 (by exact_mod_cast hLost)
  unfold readoutEightTorusEuler readoutEightBoxEuler at *
  rw [S.property.2.1]
  rw [B.property.1] at hPlanar
  linarith only [hV, hB, hLost', hPlanar]

/-- The polygon law at the Euler characteristic of the manuscript.
The remaining planar input is the bounded-hole Euler inequality. -/
theorem readoutEight_polygonMass_sum_le_of_planarEuler (root : TorusVertex L L) (n : ℕ)
    {z u g : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)))
    (hg : elementaryPolygonSeries z ≤ g)
    (hPlanar : ∀ B : ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n,
      readoutEightBoxEuler B.val + connectedBoxSupportHoleCount B ≤ 1) :
    (∑ S : RootedTorusSupport root n, readoutEightPolygonMass z u g readoutEightTorusEuler S.val) ≤
      (4 * g / u) * (contourPrefactor n * ((z ^ (-4 : ℝ) * u ^ (-2 : ℝ)) ^ ((L : ℝ)⁻¹)) ^ n) := by
  obtain ⟨encode, hInj, hEncode⟩ := exists_injective_torus_box_lift_with_coordinates root n
  apply readoutEight_polygonMass_sum_le_of_liftEuler root n hz hz₁ hu hu₁ hs hg
    readoutEightTorusEuler encode hInj
  intro S
  obtain ⟨f, lift, hf, hLost, hCoords, hAdj⟩ := hEncode S
  exact ⟨f, lift, hf, hLost, hAdj,
    readoutEight_eulerHole_le_of_planarEuler S (encode S) f lift hf hLost hCoords hAdj (hPlanar (encode S))⟩

end PEPSProofs.ReadoutBorn
