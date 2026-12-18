import PEPSProofs.SignedLocalProductEndpoint
import PEPSProofs.SignedLocalProductGeometry
import PEPSProofs.SignedLocalProductSelection
import PEPSProofs.SignedLocalProductGrowth

/-! The first t good tubes give separated endpoints on the actual
torus. Choose the endpoint entry swaps by the observed goodness mask.
Only invariance of the mask and the Gram estimate remain as input. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory
open TNLean.PEPS (TorusVertex)

noncomputable section

variable {r L t : ℕ}

/-- First t indices in the mask, using the square numbering of the packing. -/
def chosenSquares (r L : ℕ) (mask : Finset (Fin (tubePacking r L))) (h : t ≤ mask.card) :
    Fin t ↪ TubeSquare r L :=
  (firstGood mask h).trans (tubeSquareEquiv r L).symm.toEmbedding

theorem chosenSquares_mem (mask : Finset (Fin (tubePacking r L))) (h : t ≤ mask.card)
    (i : Fin t) : tubeSquareEquiv r L (chosenSquares r L mask h i) ∈ mask := by
  exact (congrArg (fun j : Fin (tubePacking r L) ↦ j ∈ mask)
    ((tubeSquareEquiv r L).apply_symm_apply (firstGood mask h i))).mpr (firstGood_mem mask h i)

/-- Swap the occupied entries of each endpoint requested by the sign pair. -/
def endpointSwaps (a : Fin t ↪ TubeSquare r L) (p : EndSigns t × EndSigns t)
    (v : TorusVertex L L) : Equiv.Perm TubeIndex :=
  if ∃ i, tubeLeft (a i) = v ∧ p.1 i = true then flipIndex true
  else if ∃ i, tubeRight (a i) = v ∧ p.2 i = true then flipIndex false
  else Equiv.refl _

variable [NeZero L] [Fact (1 < L)]

/-- Permuting the labels separately on the left and right leaves a
valid table for the rank obstruction. -/
def flippedTable (a : Fin t ↪ TubeSquare r L) (e f : Equiv.Perm (EndSigns t))
    (ω : nativeTorusSamples L 2 2) : NativeEndpoints L t r where
  input x y := nativeTorusGaussianRows (permuteSites (endpointSwaps a (e x, f y)) ω)
  left := Set.range (fun i ↦ tubeLeft (a i))
  right := Set.range (fun i ↦ tubeRight (a i))
  separated := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact tube_endpoints_separated _ _
  offLeft := by
    intro v hv x x' y
    have h (z : EndSigns t) : ¬∃ i, tubeLeft (a i) = v ∧ z i = true :=
      fun ⟨i, hi, _⟩ ↦ hv ⟨i, hi⟩
    funext s i
    rw [permuteSites_entry, permuteSites_entry]
    simp only [endpointSwaps, h, ↓reduceIte]
  offRight := by
    intro v hv x y y'
    have h (z : EndSigns t) : ¬∃ i, tubeRight (a i) = v ∧ z i = true :=
      fun ⟨i, hi, _⟩ ↦ hv ⟨i, hi⟩
    funext s i
    rw [permuteSites_entry, permuteSites_entry]
    simp only [endpointSwaps, h, ↓reduceIte]

/-- The actual branch selected by the indicators is Gaussian preserving.
The branch with too few candidates makes no changes. -/
def swapBranch (r L : ℕ) (p : EndSigns t × EndSigns t)
    (mask : Finset (Fin (tubePacking r L))) : nativeTorusSamples L 2 2 → nativeTorusSamples L 2 2 :=
  if h : t ≤ mask.card then permuteSites (endpointSwaps (chosenSquares r L mask h) p) else id

/-- Given a comparison for the actual flipped samples, the required
endpoint table follows with no extra distributional hypothesis on the
conditional signs. Invariance is only needed on the selected mask. -/
theorem hasTubeTables_of_swaps
    (good : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2))
    (hmeas : ∀ i, MeasurableSet (good i))
    (hinv : ∀ (p : EndSigns t × EndSigns t) mask ω,
      goodIndices good (swapBranch r L p mask ω) = mask ↔ goodIndices good ω = mask)
    (hgram : ∀ᵐ ω ∂nativeTorusLaw L 2 2, ∀ _h : t ≤ (goodIndices good ω).card,
      ∃ (e f : Equiv.Perm (EndSigns t)) (C₀ : ℝ), 0 < C₀ ∧ ∀ x y : EndSigns t,
        let Z := nativeTorusSquaredNorm (nativeTorusGaussianRows
          (swapBranch r L (e x, f y) (goodIndices good ω) ω))
        let ratio := Z / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2)
        (1 - 1 / (10 * (t : ℝ))) ^ t ≤ ratio ∧ ratio ≤ (1 + 1 / (10 * (t : ℝ))) ^ t) :
    HasTubeTables t r {ω | goodTubeCount good ω < (t : ℝ)} := by
  refine ⟨fun p ω ↦ swapBranch r L p (goodIndices good ω) ω, ?_, ?_⟩
  · intro p
    refine measurePreserving_select _ (measurable_goodIndices hmeas) (swapBranch r L p) ?_ (hinv p)
    intro mask
    unfold swapBranch
    split
    · exact permuteSites_preserving _
    · exact MeasurePreserving.id _
  · filter_upwards [hgram] with ω hω
    intro hw
    have h : t ≤ (goodIndices good ω).card := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [card_goodIndices]
      exact le_of_not_gt hw
    obtain ⟨e, f, C₀, hC₀, hc⟩ := hω h
    refine ⟨e.prodCongr f, flippedTable (chosenSquares r L _ h) e f ω, C₀, hC₀, ?_, ?_⟩
    · intro x y
      simp only [swapBranch, dite_eq_left h, Equiv.prodCongr_apply]
      rfl
    · intro x y
      simpa only [flippedTable, swapBranch, dite_eq_left h] using hc x y

end

end PEPSProofs.SignedLocalProduct
