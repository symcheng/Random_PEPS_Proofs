import PEPSProofs.SignedLocalProductBallMass
import PEPSProofs.SignedLocalProductPacking
import PEPSProofs.SignedLocalProductProbabilityCost
import PEPSProofs.SignedLocalProductReference

/-! The measurable tube test and its probability under the native site law.
Use a single smaller radius at all sites, including both endpoints. -/

namespace PEPSProofs.SignedLocalProduct

open TNLean.PEPS (TorusVertex)
open MeasureTheory QICLean.ComplexGaussian
open Filter Asymptotics
open scoped Topology ENNReal

noncomputable section

variable {r L : ℕ}

/-- A simultaneous reference with both endpoint labels false in every square.
Only its restriction to the 5n sites of each rectangle will be tested. -/
def blockReference (r L : ℕ) (v : TorusVertex L L) : TubeIndex → ℂ :=
  referenceEntry r (v.1.val % (2 * (2 * r + 6))) (v.2.val % (2 * (2 * r + 6))) false false

theorem blockReference_site (a : TubeSquare r L) {x y : ℕ}
    (hx : x < 2 * r + 6) (hy : y < 5) :
    blockReference r L (tubeSite x y a) = referenceEntry r x y false false := by
  simp only [blockReference, tubeSite, tube_axis_offset a.1 (x := x) (by omega),
    tube_axis_offset a.2 (x := y) (by omega)]

def referenceCore (r L : ℕ) (δ : ℝ) (j : Fin (tubePacking r L)) :
    Set (nativeTorusSamples L 2 2) :=
  let a := (tubeSquareEquiv r L).symm j
  ((((tubeBlock a).erase (tubeLeft a)).erase (tubeRight a)) : Set (TorusVertex L L)).pi
    fun v ↦ siteBall (blockReference r L v) (δ ^ 2)

theorem measurableSet_referenceCore (δ : ℝ) (j : Fin (tubePacking r L)) :
    MeasurableSet (referenceCore r L δ j) := by
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_siteBall _ _

theorem readsInterior_referenceCore (r L : ℕ) (δ : ℝ) :
    ReadsInterior r L (referenceCore r L δ) := by
  intro j a ω ω' he
  constructor
  · intro h v hv
    rw [← he v hv]
    exact h v hv
  · intro h v hv
    rw [he v hv]
    exact h v hv

/-- One choice of both labels already supplies the desired mass. -/
theorem block_subset_tubeGood (δ : ℝ) (j : Fin (tubePacking r L)) :
    let a := (tubeSquareEquiv r L).symm j
    (tubeBlock a : Set (TorusVertex L L)).pi (fun v ↦ siteBall (blockReference r L v) (δ ^ 2)) ⊆
      tubeGood r L (δ ^ 2) (referenceCore r L δ) j := by
  intro a ω h
  refine ⟨⟨?_, Or.inl ?_⟩, Or.inl ?_⟩
  · intro v hv
    exact h v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
  · have hl := h _ (tubeLeft_mem_block a)
    simp only [tubeLeft, blockReference_site a (x := 2) (y := 2) (by omega) (by decide),
      referenceEntry_left] at hl
    exact hl
  · have hr := h _ (tubeRight_mem_block a)
    simp only [tubeRight, blockReference_site a (x := 2 * r + 6 - 3) (y := 2) (by omega)
      (by decide), referenceEntry_right] at hr
    exact hr

/-- A single C works for all side lengths, radii, counts and squares,
including when the count itself depends on C. -/
theorem reference_mass_lower {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r t L : ℕ) [NeZero L] (j : Fin (tubePacking r L)),
      let δ := tubeRadius d r t
      tubeProbability C r t ≤
        (nativeTorusLaw L 2 2).real (tubeGood r L (δ ^ 2) (referenceCore r L δ) j) := by
  obtain ⟨c, hc, hb⟩ := block_mass_lower
  obtain ⟨C, hC, hcost⟩ := exists_tubeProbability_le hc hd
  refine ⟨C, hC, ?_⟩
  intro r t L inst j δ
  let a := (tubeSquareEquiv r L).symm j
  have h := hb (TorusVertex L L) TubeIndex (by norm_num [TubeIndex])
    (tubeBlock a) (blockReference r L) (fun v _ i ↦ norm_referenceEntry_le_one _ _ _ _ _ i)
    δ (tubeRadius_pos hd _ _) ((tubeRadius_le hd' _ _).trans (by norm_num))
  rw [tubeBlock_card] at h
  exact ((hcost r t).trans h).trans
    (measureReal_mono (μ := nativeTorusLaw L 2 2) (block_subset_tubeGood δ j))

end

end PEPSProofs.SignedLocalProduct
