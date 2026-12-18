import PEPSProofs.SignedLocalProductFlips

/-! The goodness mask is unaffected by the chosen endpoint swaps.
A nonendpoint condition can depend on all sites except the candidate
endpoints. At either end the test is membership in the union of the two
Frobenius balls, as in `app:separatortubes`. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory QICLean.ComplexGaussian
open ReadoutBorn (reindexSample coordinate_reindexSample)
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

variable {r L t : ℕ}

def eitherBall (left : Bool) (ρ : ℝ) : Set (Sample TubeIndex) :=
  endpointBall left false ρ ∪ endpointBall left true ρ

theorem mem_eitherBall_flip (left : Bool) (ρ : ℝ) (x : Sample TubeIndex) :
    reindexSample (flipIndex left) x ∈ eitherBall left ρ ↔ x ∈ eitherBall left ρ := by
  have h0 := Set.ext_iff.mp (flip_preimage left false ρ) x
  have h1 := Set.ext_iff.mp (flip_preimage left true ρ) x
  simp only [Set.mem_preimage, Bool.not_false, Bool.not_true] at h0 h1
  simp only [eitherBall, Set.mem_union, h0, h1, or_comm]

private theorem reindex_refl (x : Sample TubeIndex) :
    reindexSample (Equiv.refl TubeIndex) x = x := by
  ext i
  rfl

def tubeGood (r L : ℕ) (ρ : ℝ)
    (core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2))
    (j : Fin (tubePacking r L)) : Set (nativeTorusSamples L 2 2) :=
  let a := (tubeSquareEquiv r L).symm j
  core j ∩ ((fun ω ↦ ω (tubeLeft a)) ⁻¹' eitherBall true ρ) ∩
    ((fun ω ↦ ω (tubeRight a)) ⁻¹' eitherBall false ρ)

theorem measurableSet_tubeGood (ρ : ℝ)
    {core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)}
    (hm : ∀ j, MeasurableSet (core j)) (j : Fin (tubePacking r L)) :
    MeasurableSet (tubeGood r L ρ core j) := by
  have h (b : Bool) : MeasurableSet (eitherBall b ρ) :=
    (measurableSet_endpointBall _ _ _).union (measurableSet_endpointBall _ _ _)
  exact ((hm j).inter ((measurable_pi_apply _) (h true))).inter
    ((measurable_pi_apply _) (h false))

/-- Only the tensors away from all potential endpoints may enter the
nonendpoint tests. In particular they can use the whole tube interior. -/
def OffEndpoints (r L : ℕ)
    (core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)) : Prop :=
  ∀ j ω ω', (∀ v : TorusVertex L L, (∀ a : TubeSquare r L, tubeLeft a ≠ v) →
    (∀ a : TubeSquare r L, tubeRight a ≠ v) → ω v = ω' v) → (ω ∈ core j ↔ ω' ∈ core j)

variable [NeZero L] [Fact (1 < L)]

theorem tubeLeft_ne_right (a b : TubeSquare r L) : tubeLeft a ≠ tubeRight b := by
  intro h
  have hs := tube_endpoints_separated a b
  rw [h, SimpleGraph.edist_self] at hs
  exact (not_lt_of_ge bot_le) hs

/-- Endpoint permutations preserve the complete candidate mask, even
when the permuted positions were chosen from a different mask. -/
theorem goodIndices_swapBranch (ρ : ℝ)
    {core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)}
    (hc : OffEndpoints r L core) (p : EndSigns t × EndSigns t)
    (mask : Finset (Fin (tubePacking r L))) (ω : nativeTorusSamples L 2 2) :
    goodIndices (tubeGood r L ρ core) (swapBranch r L p mask ω) =
      goodIndices (tubeGood r L ρ core) ω := by
  unfold swapBranch
  split
  · rename_i ht
    let a := chosenSquares r L mask ht
    let σ := endpointSwaps a p
    have ho (v : TorusVertex L L) (hl : ∀ b : TubeSquare r L, tubeLeft b ≠ v)
        (hr : ∀ b : TubeSquare r L, tubeRight b ≠ v) : permuteSites σ ω v = ω v := by
      have hσ : σ v = Equiv.refl _ := by
        simp [σ, endpointSwaps, hl, hr]
      rw [permuteSites, hσ, reindex_refl]
    have hl (b : TubeSquare r L) :
        permuteSites σ ω (tubeLeft b) ∈ eitherBall true ρ ↔ ω (tubeLeft b) ∈ eitherBall true ρ := by
      have h : ¬∃ i, tubeRight (a i) = tubeLeft b ∧ p.2 i = true :=
        fun ⟨i, hi, _⟩ ↦ tubeLeft_ne_right _ _ hi.symm
      simp only [permuteSites, σ, endpointSwaps, h, ↓reduceIte]
      split
      · exact mem_eitherBall_flip _ _ _
      · rw [reindex_refl]
    have hr (b : TubeSquare r L) :
        permuteSites σ ω (tubeRight b) ∈ eitherBall false ρ ↔ ω (tubeRight b) ∈ eitherBall false ρ := by
      have h : ¬∃ i, tubeLeft (a i) = tubeRight b ∧ p.1 i = true :=
        fun ⟨i, hi, _⟩ ↦ tubeLeft_ne_right _ _ hi
      simp only [permuteSites, σ, endpointSwaps, h, ↓reduceIte]
      split
      · exact mem_eitherBall_flip _ _ _
      · rw [reindex_refl]
    ext j
    rw [mem_goodIndices, mem_goodIndices]
    exact and_congr (and_congr (hc j _ _ ho) (hl _)) (hr _)
  · rfl

omit [NeZero L] [Fact (1 < L)] in
private theorem choose_flip (left : Bool) (ρ : ℝ) (ω : Sample TubeIndex)
    (hw : ω ∈ eitherBall left ρ) :
    ∃ e : Equiv.Perm Bool, ∀ b : Bool, reindexSample
      (if e b then flipIndex left else Equiv.refl TubeIndex) ω ∈ endpointBall left b ρ := by
  rcases hw with h | h
  · refine ⟨Equiv.refl _, ?_⟩
    rintro (_ | _)
    · change reindexSample (Equiv.refl TubeIndex) ω ∈ _
      rwa [reindex_refl]
    · exact (Set.ext_iff.mp (flip_preimage left false ρ) ω).mpr h
  · refine ⟨Equiv.boolNot, ?_⟩
    rintro (_ | _)
    · exact (Set.ext_iff.mp (flip_preimage left true ρ) ω).mpr h
    · change reindexSample (Equiv.refl TubeIndex) ω ∈ _
      rwa [reindex_refl]

private theorem swaps_left (a : Fin t ↪ TubeSquare r L) (p : EndSigns t × EndSigns t)
    (i : Fin t) :
    endpointSwaps a p (tubeLeft (a i)) =
      if p.1 i then flipIndex true else Equiv.refl TubeIndex := by
  have h : ¬∃ j, tubeRight (a j) = tubeLeft (a i) ∧ p.2 j = true :=
    fun ⟨j, hj, _⟩ ↦ tubeLeft_ne_right _ _ hj.symm
  simp only [endpointSwaps, h, ↓reduceIte]
  simp [tubeLeft_injective.eq_iff, a.injective.eq_iff]

private theorem swaps_right (a : Fin t ↪ TubeSquare r L) (p : EndSigns t × EndSigns t)
    (i : Fin t) :
    endpointSwaps a p (tubeRight (a i)) =
      if p.2 i then flipIndex false else Equiv.refl TubeIndex := by
  have h : ¬∃ j, tubeLeft (a j) = tubeRight (a i) ∧ p.1 j = true :=
    fun ⟨j, hj, _⟩ ↦ tubeLeft_ne_right _ _ hj
  simp only [endpointSwaps, h, ↓reduceIte]
  simp [tubeRight_injective.eq_iff, a.injective.eq_iff]

/-- There are separate permutations of the left and right flip bits
which realize every requested pair of endpoint template labels. -/
theorem realize_endpoint_labels (ρ : ℝ) (a : Fin t ↪ TubeSquare r L)
    (ω : nativeTorusSamples L 2 2)
    (hl : ∀ i, ω (tubeLeft (a i)) ∈ eitherBall true ρ)
    (hr : ∀ i, ω (tubeRight (a i)) ∈ eitherBall false ρ) :
    ∃ e f : Equiv.Perm (EndSigns t), ∀ x y : EndSigns t,
      let ψ := permuteSites (endpointSwaps a (e x, f y)) ω
      ∀ i, ψ (tubeLeft (a i)) ∈ endpointBall true (x i) ρ ∧
        ψ (tubeRight (a i)) ∈ endpointBall false (y i) ρ := by
  choose el hel using fun i ↦ choose_flip true ρ _ (hl i)
  choose er her using fun i ↦ choose_flip false ρ _ (hr i)
  refine ⟨Equiv.piCongrRight el, Equiv.piCongrRight er, ?_⟩
  intro x y ψ i
  simp only [ψ, permuteSites, swaps_left, swaps_right]
  exact ⟨hel i (x i), her i (y i)⟩

/-- On any good base sample, compare only the original squared norms of
the swapped samples with the products for the labels that they realize.
All other inputs to the sign-table argument are now deterministic. -/
def TubeGramComparison (t r L : ℕ) [NeZero L] (ρ : ℝ)
    (core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)) : Prop :=
  ∀ᵐ ω ∂nativeTorusLaw L 2 2, ∀ h : t ≤ (goodIndices (tubeGood r L ρ core) ω).card,
    let a := chosenSquares r L _ h
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : EndSigns t × EndSigns t) (x y : EndSigns t),
      let ψ := permuteSites (endpointSwaps a p) ω
      (∀ i, ψ (tubeLeft (a i)) ∈ endpointBall true (x i) ρ ∧
        ψ (tubeRight (a i)) ∈ endpointBall false (y i) ρ) →
      let ratio := nativeTorusSquaredNorm (nativeTorusGaussianRows ψ) /
        (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2)
      (1 - 1 / (10 * (t : ℝ))) ^ t ≤ ratio ∧ ratio ≤ (1 + 1 / (10 * (t : ℝ))) ^ t

/-- The geometric comparison on good tubes supplies the sign-table
hypothesis of the original-law reduction. -/
theorem hasTubeTables_of_comparison (ρ : ℝ)
    {core : Fin (tubePacking r L) → Set (nativeTorusSamples L 2 2)}
    (hm : ∀ j, MeasurableSet (core j)) (hc : OffEndpoints r L core)
    (hgram : TubeGramComparison t r L ρ core) :
    HasTubeTables t r {ω | goodTubeCount (tubeGood r L ρ core) ω < (t : ℝ)} := by
  refine hasTubeTables_of_swaps _ (measurableSet_tubeGood ρ hm) ?_ ?_
  · intro p mask ω
    rw [goodIndices_swapBranch ρ hc]
  · filter_upwards [hgram] with ω hω
    intro h
    let a := chosenSquares r L _ h
    have hmem (i : Fin t) : ω ∈ tubeGood r L ρ core (firstGood _ h i) :=
      (mem_goodIndices _ _ _).mp (firstGood_mem _ h i)
    obtain ⟨e, f, hef⟩ := realize_endpoint_labels ρ a ω
      (fun i ↦ (hmem i).1.2) (fun i ↦ (hmem i).2)
    obtain ⟨C₀, hC₀, hZ⟩ := hω h
    refine ⟨e, f, C₀, hC₀, ?_⟩
    intro x y
    simp only [swapBranch, dite_eq_left h]
    exact hZ (e x, f y) x y (hef x y)

end

end PEPSProofs.SignedLocalProduct
