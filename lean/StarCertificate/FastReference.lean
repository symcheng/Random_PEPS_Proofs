import FastWitnessScratch

/-! Recompute the two-step trim with integer distances and transport the
result to the original neighbor search in the checker. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem starPlanarNearSearch_dist (x y : StarPoint) :
    starPlanarNearSearch x y ↔ (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ 2 := by
  rw [starPlanarNearSearch_iff]
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp only [starPlanarNear, coordinateAdjacent, Prod.mk.injEq]
  constructor
  · rintro (h | h | ⟨⟨u,v⟩, h₁, h₂⟩) <;> omega
  · intro h
    by_cases h₁ : (a - c).natAbs + (b - d).natAbs ≤ 1
    · by_cases he : a = c ∧ b = d
      · exact Or.inl he
      · exact Or.inr (Or.inl (by omega))
    refine Or.inr (Or.inr ?_)
    by_cases hx : a < c
    · exact ⟨(a+1,b), by omega, by omega⟩
    by_cases hx' : c < a
    · exact ⟨(a-1,b), by omega, by omega⟩
    by_cases hy : b < d
    · exact ⟨(a,b+1), by omega, by omega⟩
    · exact ⟨(a,b-1), by omega, by omega⟩

def PlanarCutSummary.trimDistance (s : PlanarCutSummary) : PlanarCutSummary :=
  {s with removed := s.removed.filter fun y ↦ ∃ x ∈ s.endpoints,
    (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ 2}

theorem PlanarCutSummary.trimDistance_eq (s : PlanarCutSummary) : s.trimDistance = s.trim := by
  simp only [trimDistance, trim, starPlanarNearSearch_dist]

def PlanarWitnessNode.checkChildDistance (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep : Bool)
    (witness : PlanarWitnessBound) : Option ℕ :=
  match witness with
  | .reference index motion => do
      let other ← lookup index
      if motion.PreservesColor ∧ other.cut = ((node.child J keep).trimDistance.map motion) ∧
          other.depth < node.header.depth ∧ (keep = true ∨ 0 < node.header.scalarAllowance) ∧
          other.scalarAllowance = (if keep then 2 else node.header.scalarAllowance - 1)
      then some other.upper else none
  | w => node.checkChildCached black lookup J keep w

theorem PlanarWitnessNode.checkChildDistance_eq (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep : Bool)
    (witness : PlanarWitnessBound) :
    node.checkChildDistance black lookup J keep witness = node.checkChildCached black lookup J keep witness := by
  cases witness <;> simp only [checkChildDistance, checkChildCached, checkChild,
    ValidReference, PlanarCutSummary.trimDistance_eq]

#print axioms PlanarWitnessNode.checkChildDistance_eq

end PEPSProofs.ReadoutBorn.CheckerboardStar
