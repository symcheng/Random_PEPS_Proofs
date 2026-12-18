import PEPSProofs.CheckerboardStarPlanarWitness

/-! The numerical prices are invariant under the same square motions
used when a witness references an earlier chart. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar.PlanarCutSummary

theorem generalUpper_map (s : PlanarCutSummary) (m : StarPlaneMotion) (hm : m.PreservesColor)
    (centerBlack : Bool) : (s.map m).generalUpper (starPlanarBlack centerBlack) =
      s.generalUpper (starPlanarBlack centerBlack) := by
  have hBlack := m.black_eq hm centerBlack
  have hi := m.leftInverse.injective
  simp only [generalUpper, endpoints_map, Finset.image_eq_empty, Finset.filter_image,
    Finset.card_image_of_injective _ hi, Function.comp_def, hBlack,
    Finset.image_val_of_injOn hi.injOn, Multiset.map_map, profile_map]

theorem spectatorUpper_map (s : PlanarCutSummary) (m : StarPlaneMotion) (hm : m.PreservesColor)
    (centerBlack : Bool) (x : StarPoint) :
    (s.map m).spectatorUpper (starPlanarBlack centerBlack) (m.apply x) =
      s.spectatorUpper (starPlanarBlack centerBlack) x := by
  have hi := m.leftInverse.injective
  simp only [spectatorUpper, spectators, endpoints_map, ← Finset.image_erase hi,
    Finset.image_val_of_injOn hi.injOn, Multiset.map_map, Function.comp_def, profile_map,
    m.black_eq hm centerBlack]

theorem priceInputs_map (s : PlanarCutSummary) (m : StarPlaneMotion) (x : StarPoint)
    (price newPrice : Finset StarPoint → ℕ)
    (hPrice : ∀ J ⊆ s.fresh x, newPrice (J.image m.apply) = price J) :
    (s.map m).priceInputs (m.apply x) newPrice = s.priceInputs x price := by
  have hi := m.leftInverse.injective
  unfold priceInputs
  rw [fresh_map, Finset.powerset_image, Finset.image_val_of_injOn (Finset.image_injOn_powerset_of_injOn hi.injOn),
    Multiset.map_map]
  refine Multiset.map_congr rfl fun J hJ ↦ ?_
  simp only [Function.comp_def, inputDivisor, fresh_map, Finset.card_image_of_injective _ hi,
    hPrice J (Finset.mem_powerset.mp hJ)]

/-- Moving a node and its child prices together gives exactly the same
integer arrays for every row of the recursion. -/
theorem deletionRow_map (s : PlanarCutSummary) (m : StarPlaneMotion) (hm : m.PreservesColor)
    (centerBlack : Bool) (x : StarPoint) (kind : PlanarDeletionKind)
    (matrix scalar newMatrix newScalar : Finset StarPoint → ℕ)
    (hMatrix : ∀ J ⊆ s.fresh x, newMatrix (J.image m.apply) = matrix J)
    (hScalar : ∀ J ⊆ s.fresh x, newScalar (J.image m.apply) = scalar J) :
    (s.map m).deletionRow (starPlanarBlack centerBlack) (m.apply x) kind newMatrix newScalar =
      s.deletionRow (starPlanarBlack centerBlack) x kind matrix scalar := by
  have hEmpty : newMatrix ∅ = matrix ∅ := by simpa using hMatrix ∅ (Finset.empty_subset _)
  cases kind <;> simp [deletionRow, profile_map, m.black_eq hm centerBlack, hEmpty,
    priceInputs_map s m x matrix newMatrix hMatrix, priceInputs_map s m x scalar newScalar hScalar,
    spectatorUpper_map s m hm centerBlack x]

end PEPSProofs.ReadoutBorn.CheckerboardStar.PlanarCutSummary
