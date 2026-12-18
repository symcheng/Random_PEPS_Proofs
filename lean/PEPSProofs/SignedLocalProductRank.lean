import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Choose
import PEPSProofs.TorusPrefixEstimator

/-!
The deterministic cut in the proof of `thm:signedlocalproducts`. The table
varies tensors only at the two families of endpoints. Separation across
these families suffices even if a ball meets several endpoints on one side.
-/

namespace PEPSProofs.SignedLocalProduct

variable {V X Y : Type*} {G : SimpleGraph V} {T : V → Type*} {r K : ℕ}

/-- The row choice changes inputs only on the left, and the column choice
only on the right. All tensors off both endpoint sets are frozen. -/
structure EndpointTable (G : SimpleGraph V) (T : V → Type*) (r : ℕ) (X Y : Type*) where
  input : X → Y → (v : V) → T v
  left : Set V
  right : Set V
  separated : ∀ u ∈ left, ∀ v ∈ right, 2 * (r : ℕ∞) < G.edist u v
  offLeft : ∀ v ∉ left, ∀ x x' y, input x y v = input x' y v
  offRight : ∀ v ∉ right, ∀ x y y', input x y v = input x y' v

/-- Each factor has one center fixed for all inputs. -/
def IsLocal (G : SimpleGraph V) (r : ℕ) (f : ((v : V) → T v) → ℂ) : Prop :=
  ∃ c : V, ∀ a b, (∀ v, G.edist c v ≤ r → a v = b v) → f a = f b

/-- A closed radius-`r` ball cannot see both sides of the cut. -/
theorem one_side (E : EndpointTable G T r X Y) {f : ((v : V) → T v) → ℂ}
    (hf : IsLocal G r f) :
    (∀ x y y', f (E.input x y) = f (E.input x y')) ∨
    (∀ x x' y, f (E.input x y) = f (E.input x' y)) := by
  obtain ⟨c, hc⟩ := hf
  by_cases h : ∃ u ∈ E.left, G.edist c u ≤ r
  · obtain ⟨u, hu, hcu⟩ := h
    left
    intro x y y'
    apply hc
    intro v hcv
    apply E.offRight v _ x y y'
    intro hv
    apply (E.separated u hu v hv).not_ge
    rw [two_mul]
    rw [G.edist_comm (u := c) (v := u)] at hcu
    exact G.edist_triangle.trans (add_le_add hcu hcv)
  · right
    intro x x' y
    exact hc _ _ fun v hv ↦ E.offLeft v (fun hvl ↦ h ⟨v, hvl, hv⟩) x x' y

/-- A finite product separates without dividing by any factor. This
also covers vanishing factors and the empty product. -/
theorem product_factors [Nonempty X] [Nonempty Y] (E : EndpointTable G T r X Y)
    {n : ℕ} (f : Fin n → ((v : V) → T v) → ℂ) (hf : ∀ i, IsLocal G r (f i)) :
    ∃ a : X → ℂ, ∃ b : Y → ℂ, ∀ x y, (∏ i, f i (E.input x y)) = a x * b y := by
  have hsplit (i : Fin n) :
      ∃ a : X → ℂ, ∃ b : Y → ℂ, ∀ x y, f i (E.input x y) = a x * b y := by
    rcases one_side E (hf i) with h | h
    · obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun x ↦ f i (E.input x y₀), fun _ ↦ 1,
        fun x y ↦ (h x y y₀).trans (mul_one _).symm⟩
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨fun _ ↦ 1, fun y ↦ f i (E.input x₀ y),
        fun x y ↦ (h x x₀ y).trans (one_mul _).symm⟩
  choose a b hab using hsplit
  refine ⟨fun x ↦ ∏ i, a i x, fun y ↦ ∏ i, b i y, fun x y ↦ ?_⟩
  simp only [hab, Finset.prod_mul_distrib]

/-- Each summand may have its own number of factors and fixed centers.
On independent row and column choices the estimator factors through
a complex vector space of dimension `K`. -/
theorem rank_le [Nonempty X] [Nonempty Y] [Fintype Y] (E : EndpointTable G T r X Y)
    (n : Fin K → ℕ) (f : (k : Fin K) → Fin (n k) → ((v : V) → T v) → ℂ)
    (hf : ∀ k i, IsLocal G r (f k i)) (A : Matrix X Y ℂ)
    (hA : ∀ x y, A x y = ∑ k, ∏ i, f k i (E.input x y)) : A.rank ≤ K := by
  choose a b hab using fun k ↦ product_factors E (f k) (hf k)
  let L : Matrix X (Fin K) ℂ := Matrix.of fun x k ↦ a k x
  let R : Matrix (Fin K) Y ℂ := Matrix.of b
  have heq : A = L * R := by
    ext x y
    rw [hA, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hab k x y
  rw [heq]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans_eq (Fintype.card_fin K))

/-- Sampling rows and columns with replacement preserves the rank
obstruction on every square of side `K + 1`. -/
theorem det_submatrix_eq_zero [Fintype Y] (A : Matrix X Y ℂ) (hA : A.rank ≤ K)
    (rows : Fin (K + 1) → X) (cols : Fin (K + 1) → Y) :
    (A.submatrix rows cols).det = 0 := by
  by_contra hdet
  have h := (A.rank_submatrix_le rows cols).trans hA
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at h
  exact (Nat.not_succ_le_self K) h

open TNLean.PEPS (torusGraph TorusVertex)

/-- The estimator on the `p = D = 2` square torus with one Boolean sign at
each end of each of the `t` tubes. The input and separation hypotheses are
the deterministic data needed after conditioning on the selected tubes. -/
theorem torus_rank_le {L t : ℕ} [NeZero L] [Fact (1 < L)]
    (left right : Fin t → TorusVertex L L)
    (hsep : ∀ i j, 2 * (r : ℕ∞) < (torusGraph L L).edist (left i) (right j))
    (input : (Fin t → Bool) → (Fin t → Bool) → SquareTorusRows L 2 2)
    (hleft : ∀ v ∉ Set.range left, ∀ x x' y, input x y v = input x' y v)
    (hright : ∀ v ∉ Set.range right, ∀ x y y', input x y v = input x y' v)
    (n : Fin K → ℕ) (f : (k : Fin K) → Fin (n k) → SquareTorusRows L 2 2 → ℂ)
    (hf : ∀ k i, ∃ c, ∀ a b : SquareTorusRows L 2 2,
      (∀ v ∈ torusPrefixBall c r, a v = b v) → f k i a = f k i b)
    (A : Matrix (Fin t → Bool) (Fin t → Bool) ℂ)
    (hA : ∀ x y, A x y = ∑ k, ∏ i, f k i (input x y)) : A.rank ≤ K := by
  let E : EndpointTable (torusGraph L L) (fun v ↦ Fin 2 → SiteIndex (torusGraph L L) 2 v → ℂ)
      r (Fin t → Bool) (Fin t → Bool) := {
    input := input
    left := Set.range left
    right := Set.range right
    separated := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hsep i j
    offLeft := hleft
    offRight := hright }
  refine rank_le E n f ?_ A hA
  intro k i
  obtain ⟨c, hc⟩ := hf k i
  refine ⟨c, fun a b h ↦ hc a b fun v hv ↦ h v ?_⟩
  simpa [torusPrefixBall] using hv

end PEPSProofs.SignedLocalProduct
