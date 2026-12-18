import PEPSProofs.SignedLocalProductBlocks
import PEPSProofs.SignedLocalProductIndependence
import PEPSProofs.SignedLocalProductMask
import PEPSProofs.SignedLocalProductReduction

/-! The packed rectangles on the original Gaussian torus. The core test
is local to the other 5n - 2 sites of a rectangle. Disjointness, independence,
selection and sign averaging are consequences of this geometry. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open Filter Asymptotics
open scoped Topology ENNReal

variable {r L : ℕ}

/-- The candidate index j numbers a full 5-by-(2r+6) rectangle. -/
def ReadsInterior (r L : ℕ)
    (core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)) : Prop :=
  ∀ j, let a := (tubeSquareEquiv r L).symm j
       ReadsBlock (((tubeBlock a).erase (tubeLeft a)).erase (tubeRight a)) (core j)

/-- A test of the nonendpoint sites of one rectangle cannot use
either endpoint of any rectangle in the packing. -/
theorem ReadsInterior.offEndpoints
    {core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)}
    (hc : ReadsInterior r L core) : OffEndpoints r L core := by
  intro j ω ω' he
  refine hc j ω ω' fun v hv ↦ ?_
  let a := (tubeSquareEquiv r L).symm j
  obtain ⟨hr, hv'⟩ := Finset.mem_erase.mp hv
  obtain ⟨hl, hva⟩ := Finset.mem_erase.mp hv'
  refine he v ?_ ?_
  · intro b hb
    by_cases h : a = b
    · subst b
      exact hl hb.symm
    · exact Finset.disjoint_left.mp (tubeBlock_disjoint h) hva (hb ▸ tubeLeft_mem_block b)
  · intro b hb
    by_cases h : a = b
    · subst b
      exact hr hb.symm
    · exact Finset.disjoint_left.mp (tubeBlock_disjoint h) hva (hb ▸ tubeRight_mem_block b)

/-- The complete tests, including both endpoint unions, depend on
disjoint sets of independent Gaussian site samples. -/
theorem tubeGood_independent [NeZero L] (ρ : ℝ)
    {core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)}
    (hm : ∀ j, MeasurableSet (core j)) (hc : ReadsInterior r L core) :
    Pairwise fun j k ↦ IndepSet (tubeGood r L ρ core j) (tubeGood r L ρ core k)
      (nativeTorusLaw L 2 2) := by
  have hread (j : Fin (tubePacking r L)) :
      ReadsBlock (tubeBlock ((tubeSquareEquiv r L).symm j)) (tubeGood r L ρ core j) := by
    intro ω ω' he
    have h := hc j ω ω' fun v hv ↦ he v
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
    simp only [tubeGood, Set.mem_inter_iff, Set.mem_preimage, h, he _ (tubeLeft_mem_block _),
      he _ (tubeRight_mem_block _)]
  intro j k hjk
  have hne : (tubeSquareEquiv r L).symm j ≠ (tubeSquareEquiv r L).symm k :=
    fun he ↦ hjk ((tubeSquareEquiv r L).symm.injective he)
  have hd := tubeBlock_disjoint hne
  exact independent_blocks (fun _ ↦ law TubeIndex) hd
    (measurableSet_tubeGood ρ hm j) (measurableSet_tubeGood ρ hm k) (hread j) (hread k)

/-- Conditional reduction with the paper's actual packing, quantifiers,
local products and Gaussian law. It remains to supply concrete interior
tests with the one-rectangle probability and simultaneous Gram bounds. -/
theorem native_conclusions_of_packed_comparison (K r : ℕ → ℕ)
    (A : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ)
    (hA₀ : Measurable (A 0))
    (hlocal : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A n))
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hr : (fun n ↦ (r n : ℝ)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ) / Real.log (Real.log ((n+1)^2 : ℕ))))
    (hsmall : (fun n ↦ (K n : ℝ) ^ 2 * ((r n : ℝ) + 1)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ)))
    {C : ℝ} (hC : 1 ≤ C) (ρ : ℕ → ℝ)
    (core : ∀ n : ℕ, Fin (tubePacking (r n) (n+1)) → Set (nativeTorusSamples (n+1) 2 2))
    (hmeas : ∀ᶠ n in atTop, ∀ j, MeasurableSet (core n j))
    (hcore : ∀ᶠ n in atTop, ReadsInterior (r n) (n+1) (core n))
    (hprob : ∀ᶠ n in atTop, ∀ j,
      tubeProbability C (r n) (tubeCount C (r n) ((n+1)^2)) ≤
        (nativeTorusLaw (n+1) 2 2).real (tubeGood (r n) (n+1) (ρ n) (core n) j))
    (hgram : ∀ᶠ n in atTop,
      TubeGramComparison (tubeCount C (r n) ((n+1)^2)) (r n) (n+1) (ρ n) (core n)) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
      {ω | signedLocalRelativeError n (A n) ω < ε}) atTop (𝓝 0)) ∧
      1 ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (signedLocalRelativeError n (A n) ω)
        ∂nativeTorusLaw (n+1) 2 2) atTop := by
  refine native_conclusions_of_tubes K r A hA₀ hlocal hK hr hsmall hC
    (fun n ↦ tubeGood (r n) (n+1) (ρ n) (core n)) ?_ ?_ hprob ?_
  · filter_upwards [hmeas] with n hn
    exact measurableSet_tubeGood (ρ n) hn
  · filter_upwards [hmeas, hcore] with n hm hc
    exact tubeGood_independent (ρ n) hm hc
  · filter_upwards [hmeas, hcore, hgram] with n hm hc hg
    intro inst
    exact hasTubeTables_of_comparison (ρ n) hm hc.offEndpoints hg

end PEPSProofs.SignedLocalProduct
