import PEPSProofs.SignedLocalProductTubeEvent
import PEPSProofs.SignedLocalProductExterior

/-! From local tube maps to the simultaneous comparison in
`app:separatortubes`. The almost sure positivity argument uses the
original, unmodified Gaussian sample. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory QICLean.ComplexGaussian
open scoped Matrix
noncomputable section

variable {r L t : ℕ} {δ : ℝ}

/-- Frobenius tests at every site relative to a specific pair of labels. -/
def TubeClose (a : TubeSquare r L) (ω : nativeTorusSamples L 2 2) (x y : Bool) (δ : ℝ) : Prop :=
  ∀ (u : Fin (2 * r + 6)) (v : Fin 5),
    ω (tubeSite u v a) ∈ siteBall (referenceEntry r u v x y) (δ ^ 2)

theorem tubeClose_of_tests (j : Fin (tubePacking r L)) (ω : nativeTorusSamples L 2 2)
    (x y : Bool) (hc : ω ∈ referenceCore r L δ j) :
    let a := (tubeSquareEquiv r L).symm j
    ω (tubeLeft a) ∈ endpointBall true x (δ ^ 2) →
    ω (tubeRight a) ∈ endpointBall false y (δ ^ 2) →
    TubeClose a ω x y δ := by
  intro a hl hr u v
  by_cases el : (u.val, v.val) = (2, 2)
  · rw [Prod.mk.injEq] at el
    rw [el.1, el.2, referenceEntry_left]
    exact hl
  by_cases er : (u.val, v.val) = (2 * r + 6 - 3, 2)
  · rw [Prod.mk.injEq] at er
    rw [er.1, er.2, referenceEntry_right]
    exact hr
  have hleft : tubeSite u v a ≠ tubeLeft a := by
    intro h
    have e := tubeSite_offsets (p := (u, v)) (q := (⟨2, by omega⟩, ⟨2, by decide⟩)) h
    exact el (congrArg (fun p ↦ (p.1.val, p.2.val)) e)
  have hright : tubeSite u v a ≠ tubeRight a := by
    intro h
    have e := tubeSite_offsets (p := (u, v)) (q := (⟨2 * r + 6 - 3, by omega⟩, ⟨2, by decide⟩)) h
    exact er (congrArg (fun p ↦ (p.1.val, p.2.val)) e)
  have h := hc (tubeSite u v a) (Finset.mem_erase.mpr ⟨hright, Finset.mem_erase.mpr
    ⟨hleft, tubeSite_mem_block a u.isLt v.isLt⟩⟩)
  simpa only [blockReference_site a u.isLt v.isLt, referenceEntry_nonendpoint el er _ _ x y]
    using h

variable [NeZero L] [Fact (1 < L)]

/-- The indicators alone suffice to retain the interior tests after each swap. -/
theorem selected_tube_close (ω : nativeTorusSamples L 2 2)
    (h : t ≤ (goodIndices (tubeGood r L (δ ^ 2) (referenceCore r L δ)) ω).card)
    (p : EndSigns t × EndSigns t) (x y : EndSigns t) :
    let a := chosenSquares r L _ h
    let ψ := permuteSites (endpointSwaps a p) ω
    (∀ i, ψ (tubeLeft (a i)) ∈ endpointBall true (x i) (δ ^ 2) ∧
      ψ (tubeRight (a i)) ∈ endpointBall false (y i) (δ ^ 2)) →
    ∀ i, TubeClose (a i) ψ (x i) (y i) δ := by
  intro a ψ hhit i
  let good := tubeGood r L (δ ^ 2) (referenceCore r L δ)
  have he : goodIndices good ψ = goodIndices good ω := by
    have hi := goodIndices_swapBranch (δ ^ 2) (readsInterior_referenceCore r L δ).offEndpoints
      p (goodIndices good ω) ω
    rw [swapBranch, dite_eq_left (show t ≤ (goodIndices good ω).card from h)] at hi
    exact hi
  have hm : tubeSquareEquiv r L (a i) ∈ goodIndices good ψ := by
    rw [he]
    exact chosenSquares_mem _ h i
  have hg := (mem_goodIndices _ _ _).mp hm
  have ht := tubeClose_of_tests _ ψ (x i) (y i)
    (show ψ ∈ referenceCore r L δ (tubeSquareEquiv r L (a i)) from hg.1.1)
  simp only [Equiv.symm_apply_apply] at ht
  exact ht (hhit i).1 (hhit i).2

variable {B P : Type} [Fintype B] [Fintype P]

/-- A one-rectangle assertion with no exterior and no randomness. -/
def TubeMatrixBound (V : Matrix P B ℂ) (x y : Bool) (t : ℕ) : Prop :=
  let η := 1 / (10 * (t : ℝ))
  let z := if x = y then (17 / 16 : ℝ) else 1 / 2
  ∀ u : B → ℂ,
    (1 - η) * z * (∑ b, ‖u b‖ ^ 2) ≤ (∑ p, ‖(V *ᵥ u) p‖ ^ 2) ∧
    (∑ p, ‖(V *ᵥ u) p‖ ^ 2) ≤ (1 + η) * z * ∑ b, ‖u b‖ ^ 2

theorem exterior_ratio {K : Type} [Fintype K] (V : Fin t → Matrix P B ℂ)
    (E : K → (Fin t → B) → ℂ) (ht : 1 ≤ t) (hE : 0 < exteriorWeight E)
    (x y : EndSigns t) (hV : ∀ i, TubeMatrixBound (V i) (x i) (y i) t) :
    let ratio := tubeExteriorNormSq V E /
      (exteriorWeight E * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2)
    (1 - 1 / (10 * (t : ℝ))) ^ t ≤ ratio ∧ ratio ≤ (1 + 1 / (10 * (t : ℝ))) ^ t := by
  let z (i : Fin t) := if x i = y i then (17 / 16 : ℝ) else 1 / 2
  have hz (i) : 0 < z i := by unfold z; split <;> norm_num
  have hp : 0 < exteriorWeight E * ∏ i, z i :=
    mul_pos hE (Finset.prod_pos fun i _ ↦ hz i)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 / (10 * (t : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 10 * (t : ℝ))]
    linarith
  have h := tubeExteriorNormSq_bounds V z (by positivity) hu (fun i ↦ (hz i).le) hV E
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact le_trans (by apply le_of_eq; ring) h.1
  · apply (div_le_iff₀ hp).mpr
    exact le_trans h.2 (by apply le_of_eq; ring)

/-- Split the unmodified Gaussian norm once to get positivity. All sign
variants then use the same exterior, even when the selection depends on ω. -/
theorem comparison_of_tube_maps (ht : 1 ≤ t)
    (V : TubeSquare r L → nativeTorusSamples L 2 2 → Matrix P B ℂ)
    {K : (Fin t ↪ TubeSquare r L) → Type} [∀ a, Fintype (K a)]
    (E : ∀ a : Fin t ↪ TubeSquare r L, nativeTorusSamples L 2 2 → K a → (Fin t → B) → ℂ)
    (hcut : ∀ a ω, nativeTorusSquaredNorm (nativeTorusGaussianRows ω) =
      tubeExteriorNormSq (fun i ↦ V (a i) ω) (E a ω))
    (hfix : ∀ a ω (p : EndSigns t × EndSigns t),
      E a (permuteSites (endpointSwaps a p) ω) = E a ω)
    (hlocal : ∀ a ω x y, TubeClose a ω x y δ → TubeMatrixBound (V a ω) x y t) :
    TubeGramComparison t r L (δ ^ 2) (referenceCore r L δ) := by
  filter_upwards [nativeTorusSquaredNorm_ae_pos (L := L) (D := 2) (p := 2)
    (by decide) (by decide)] with ω hω
  intro h a
  have hpos := exteriorWeight_pos_of_tubeExteriorNormSq_pos
    (fun i ↦ V (a i) ω) (E a ω) ((hcut a ω) ▸ hω)
  refine ⟨exteriorWeight (E a ω), hpos, ?_⟩
  intro p x y ψ hlabels
  have hc := selected_tube_close ω h p x y hlabels
  have he : E a ψ = E a ω := hfix a ω p
  rw [hcut a ψ, he]
  exact exterior_ratio (fun i ↦ V (a i) ψ) (E a ω) ht hpos x y
    (fun i ↦ hlocal _ _ _ _ (hc i))

end

end PEPSProofs.SignedLocalProduct
