import PEPSProofs.SignedLocalProductAssignments
import PEPSProofs.SignedLocalProductComparison
import PEPSProofs.SignedLocalProductCut
import PEPSProofs.SignedLocalProductRectangle

/-! Cut the native torus along all selected tube boundaries at once.
Only the outside tensors enter the joint exterior amplitude. -/

namespace PEPSProofs.SignedLocalProduct

open TNLean.PEPS (TorusVertex torusBondNetwork_one)
open QICLean.ComplexGaussian

noncomputable section

variable {r L t : ℕ}

/-- Combine the two TNLean bond assignments into one labelled assignment. -/
def torusFactor (ω : nativeTorusSamples L 2 2) (v : TorusVertex L L)
    (σ : TorusVertex L L → Fin 2) (τ : TorusBond L → Fin 2) : ℂ :=
  coordinate (σ v, τ (torusLeg v true true), τ (torusLeg v false true),
    τ (torusLeg v true false), τ (torusLeg v false false)) (ω v)

theorem norm_eq_bond_sum [NeZero L] (ω : nativeTorusSamples L 2 2) :
    nativeTorusSquaredNorm (nativeTorusGaussianRows ω) =
      ∑ σ, ‖∑ τ, ∏ v, torusFactor ω v σ τ‖ ^ 2 := by
  unfold nativeTorusSquaredNorm
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, torusBondNetwork_one,
    ← (pairedBonds (Fin 2) (TorusVertex L L)).sum_comp, Fintype.sum_prod_type]
  rfl

def sampleArray (s : TubeSquare r L) (ω : nativeTorusSamples L 2 2) : TubeArray r :=
  fun p j ↦ coordinate j (ω (tubeSite p.1 p.2 s))

variable (a : Fin t ↪ TubeSquare r L)

/-- Label retrieval on the four legs of an interior tensor. -/
theorem tube_leg_assignment (τ : TorusBond L → Fin 2) (i : Fin t) (p : TubePos r)
    (d e : Bool) :
    let β := bondAssignments (Fin 2) (tubeBondEquiv a) τ
    τ (torusLeg (tubeSite p.1 p.2 (a i)) d e) =
      Sum.elim (β.1 i) (β.2.2 i) (tubeLeg p d e) := by
  intro β
  have h := (tubeBondEquiv_leg a i p d e)
  rw [← Equiv.eq_symm_apply] at h
  rw [h]
  cases tubeLeg p d e <;> rfl

/-- The last branch is unreachable at every exterior vertex. -/
def exteriorBits (b : Fin t → TubeInput r) (j : OutsideBond a → Fin 2) (u : TorusBond L) :
    Fin 2 :=
  match tubeBondEquiv a u with
  | .inl k => j k
  | .inr (i, .inl q) => b i q
  | .inr (_, .inr _) => 0

theorem exterior_leg_assignment (τ : TorusBond L → Fin 2) (k : OutsideVertex a) (d e : Bool) :
    let β := bondAssignments (Fin 2) (tubeBondEquiv a) τ
    τ (torusLeg k.val d e) = exteriorBits a β.1 β.2.1 (torusLeg k.val d e) := by
  intro β
  unfold exteriorBits
  cases h : tubeBondEquiv a (torusLeg k.val d e) with
  | inl j =>
    exact congrArg τ ((Equiv.eq_symm_apply _).mpr h)
  | inr z =>
    rcases z with ⟨i, q | q⟩
    · exact congrArg τ ((Equiv.eq_symm_apply _).mpr h)
    · exact False.elim (tubeBondEquiv_outside a k d e i q h)

def exteriorFactor (ω : nativeTorusSamples L 2 2) (k : OutsideVertex a)
    (σ : OutsideVertex a → Fin 2) (b : Fin t → TubeInput r) (j : OutsideBond a → Fin 2) : ℂ :=
  let f := exteriorBits a b j
  let v := k.val
  coordinate (σ k, f (torusLeg v true true), f (torusLeg v false true),
    f (torusLeg v true false), f (torusLeg v false false)) (ω v)

variable [NeZero L]

def nativeExterior (ω : nativeTorusSamples L 2 2) :
    (OutsideVertex a → Fin 2) → (Fin t → TubeInput r) → ℂ :=
  cutExterior (exteriorFactor a ω)

/-- Exact equality on each sample. No conditioning or positivity is needed. -/
theorem native_norm_cut (ω : nativeTorusSamples L 2 2) :
    nativeTorusSquaredNorm (nativeTorusGaussianRows ω) =
      tubeExteriorNormSq (fun i ↦ rectangleMatrix (sampleArray (a i) ω)) (nativeExterior a ω) := by
  rw [norm_eq_bond_sum]
  refine cutNormSq_eq_tubeExteriorNormSq (tubeVertexEquiv a)
    (vertexAssignments (Fin 2) (tubeVertexEquiv a))
    (bondAssignments (Fin 2) (tubeBondEquiv a)) (torusFactor ω)
    (fun i p σ b q ↦ sampleArray (a i) ω p (tubeIndex p σ b q))
    (exteriorFactor a ω) ?_ ?_
  · intro σ τ i p
    simp only [tubeVertexEquiv_symm_inr, torusFactor, tube_leg_assignment a τ i p]
    rfl
  · intro σ τ k
    simp only [tubeVertexEquiv_symm_inl, torusFactor, exterior_leg_assignment a τ k]
    rfl

/-- No endpoint transposition touches an exterior tensor. -/
theorem nativeExterior_permute (ω : nativeTorusSamples L 2 2) (p : EndSigns t × EndSigns t) :
    nativeExterior a (permuteSites (endpointSwaps a p) ω) = nativeExterior a ω := by
  have hf (k : OutsideVertex a) : endpointSwaps a p k.val = Equiv.refl _ := by
    have hl : ¬ ∃ i, tubeLeft (a i) = k.val ∧ p.1 i = true := by
      rintro ⟨i, hi, _⟩
      exact k.property ⟨(i, ⟨2, by omega⟩, ⟨2, by decide⟩), hi⟩
    have hr : ¬ ∃ i, tubeRight (a i) = k.val ∧ p.2 i = true := by
      rintro ⟨i, hi, _⟩
      exact k.property ⟨(i, ⟨2 * r + 6 - 3, by omega⟩, ⟨2, by decide⟩), hi⟩
    simp only [endpointSwaps, hl, hr, ↓reduceIte]
  unfold nativeExterior
  apply congrArg cutExterior
  funext k σ b j
  simp only [exteriorFactor, permuteSites, hf]
  rfl

/-- A finite-dimensional claim about a single deterministic rectangle.
There are no torus, exterior, measurability or sign-selection hypotheses. -/
def RectangleBound (r t : ℕ) (δ : ℝ) : Prop :=
  ∀ (A : TubeArray r) (x y : Bool),
    (∀ p, ∑ i, ‖A p i - referenceArray r x y p i‖ ^ 2 ≤ δ ^ 2) →
    TubeMatrixBound (rectangleMatrix A) x y t

theorem comparison_of_rectangle [Fact (1 < L)] {δ : ℝ} (ht : 1 ≤ t)
    (h : RectangleBound r t δ) :
    TubeGramComparison t r L (δ ^ 2) (referenceCore r L δ) := by
  refine comparison_of_tube_maps ht
    (fun a ω ↦ rectangleMatrix (sampleArray a ω)) (fun a ↦ nativeExterior a)
    (fun a ↦ native_norm_cut a) (fun a ↦ nativeExterior_permute a) ?_
  intro s ω x y hclose
  exact h _ x y (fun p ↦ hclose p.1 p.2)

end

end PEPSProofs.SignedLocalProduct
