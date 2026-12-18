import PEPSProofs.BiasConstantPartialAssignments
import PEPSProofs.BiasConstantPartialModel
import PEPSProofs.BiasConstantWickReduction

/-! Insert the checked 196-state partial map model in the fixed-bias
reduction. The probabilistic expansion still has to be proved. -/

open SimpleGraph
open TNLean.PEPS (TorusVertex)

noncomputable section

namespace PEPSProofs.BiasConstant

open PartialSpin

/-- On a marked edge, both endpoint spins must allow the same nonzero
ket and bra bits. -/
theorem partial_bond {V : Type*} [DecidableEq V] (x : V → Spin) {u v : V} (h : u ≠ v) :
    model.bond x s(u,v) = (common (data (x u)) (data (x v)) : ℝ) := by
  rw [model.bond_eq x h, ← mult_eq, mult]
  exact congrArg Nat.cast (checked_common (List.get_mem _ _) (List.get_mem _ _))

/-- The physical trace permits the zero assignment as well as the
nonzero assignments shared with the identity. -/
theorem partial_site_cost (x : Spin) :
    model.A x = (1 + (common (data x) (site 194) : ℝ)) *
      (1 / 1152 : ℝ) ^ ((data x).size - 1) := by
  have hc : overlap (data x).bits (mask 1 2 3 4) = common (data x) (site 194) :=
    checked_common (List.get_mem _ _) identity_mem
  obtain ⟨h₁, h₄, _⟩ := site_bounds x
  have hn : 3 = 4 - (data x).size + ((data x).size - 1) := by omega
  change cost x = _
  rw [cost, Site.cost, denom, hc]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  rw [hn, pow_add, div_pow, one_pow]
  field_simp

/-- No local test remains as a hypothesis in the connected spin bound. -/
theorem partial_spin_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v, G.degree v ≤ 4) :
    model.spinSum G.edgeFinset ≤ model.rootCost * 1.056 ^ Fintype.card V := by
  exact model.spinSum_le G rows hc hd

theorem partial_expansionBound_le {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (K : Finset (TorusVertex L L)) :
    model.expansionBound K ≤ wickBound model.rootCost K := by
  exact model.expansionBound_le rows K

/-- The three remaining inputs to the fixed-bias theorem. No numerical
row bound or graph summation estimate is assumed. -/
theorem fixed_bias_of_partial_expansion (he : model.Expansion)
    (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_wick_model model he rows ha ht

end PEPSProofs.BiasConstant
