import PEPSProofs.GaugeGroupingFiniteGluing

/-! Contract only the three active track labels on a native rectangular seam. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

/-- Low, middle, and high track rows in an individual gate tile. -/
def gateTrackRow : Fin 3 ↪ Fin 7 where
  toFun := ![0, 3, 6]
  inj' := by decide

/-- A seam with three active tracks carries zero on its other rows. -/
def fillGateTrackRow {X : Type*} [Zero X] (x : Fin 3 → X) : Fin 7 → X :=
  ![x 0, 0, 0, x 1, 0, 0, x 2]

@[simp] theorem fillGateTrackRow_gateTrackRow {X : Type*} [Zero X] (x : Fin 3 → X) (i : Fin 3) :
    fillGateTrackRow x (gateTrackRow i) = x i := by
  fin_cases i <;> rfl

theorem fillGateTrackRow_offTrack {X : Type*} [Zero X] (x : Fin 3 → X) (j : Fin 7)
    (h : j ∉ Set.range gateTrackRow) : fillGateTrackRow x j = 0 := by
  fin_cases j <;>
    first
    | rfl
    | exact (h ⟨0, rfl⟩).elim
    | exact (h ⟨1, rfl⟩).elim
    | exact (h ⟨2, rfl⟩).elim

theorem fillGateTrackRow_eq_of_support {X : Type*} [Zero X] (q : Fin 7 → X)
    (h : ∀ j, j ∉ Set.range gateTrackRow → q j = 0) :
    fillGateTrackRow (q ∘ gateTrackRow) = q := by
  funext j
  by_cases hh : j ∈ Set.range gateTrackRow
  · obtain ⟨i, rfl⟩ := hh
    exact fillGateTrackRow_gateTrackRow _ i
  · rw [fillGateTrackRow_offTrack _ j hh, h j hh]

/-- Sum over the three active rows if any label on an unused row kills the integrand. -/
theorem sum_gateTrackRow {X M : Type*} [Zero X] [Fintype X] [AddCommMonoid M]
    (f : (Fin 7 → X) → M) (h : ∀ q, ¬ (∀ j, j ∉ Set.range gateTrackRow → q j = 0) → f q = 0) :
    (∑ q, f q) = ∑ x : Fin 3 → X, f (fillGateTrackRow x) := by
  classical
  let E : (Fin 3 → X) ↪ (Fin 7 → X) :=
    ⟨fillGateTrackRow, fun x y hxy ↦ funext fun i ↦ by
      simpa only [fillGateTrackRow_gateTrackRow] using congrFun hxy (gateTrackRow i)⟩
  change (∑ q, f q) = ∑ x, f (E x)
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ h q ?_
  intro hs
  apply hq
  exact Finset.mem_map.mpr ⟨q ∘ gateTrackRow, Finset.mem_univ _, fillGateTrackRow_eq_of_support q hs⟩

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

private abbrev Boundary (R : Finset V) := {e : Edge Γ // IsRegionBoundaryEdge R e}

/-- Glue disjoint regions by summing over the three active rows of their seam. -/
theorem graphOpenRegionNetwork_union_trackSeam {d : ℕ} [NeZero d]
    {P : V → Type*} (A : (v : V) → (IncidentEdge Γ v → Fin d) → P v → ℂ)
    (R S : Finset V) (hd : Disjoint R S)
    (θ : Boundary (R ∪ S) → Fin d) (σ : (v : (R ∪ S : Finset V)) → P v.val)
    (E : Fin 7 ≃ RegionJoiningEdge (Γ := Γ) R S)
    (hz : ∀ μ : RegionJoiningEdge (Γ := Γ) R S → Fin d,
      ¬ (∀ j, j ∉ Set.range gateTrackRow → μ (E j) = 0) →
        graphOpenRegionNetwork A S (finiteGluingBoundary R S S 0 μ θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) = 0) :
    graphOpenRegionNetwork A (R ∪ S) θ σ =
      ∑ x : Fin 3 → Fin d,
        graphOpenRegionNetwork A R (finiteGluingBoundary R S R 0 (fillGateTrackRow x ∘ E.symm) θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
        graphOpenRegionNetwork A S (finiteGluingBoundary R S S 0 (fillGateTrackRow x ∘ E.symm) θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) := by
  classical
  rw [graphOpenRegionNetwork_union_fin A R S hd,
    ← (E.arrowCongr (Equiv.refl (Fin d))).sum_comp]
  change (∑ q : Fin 7 → Fin d,
      graphOpenRegionNetwork A R (finiteGluingBoundary R S R 0 (q ∘ E.symm) θ)
        (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
      graphOpenRegionNetwork A S (finiteGluingBoundary R S S 0 (q ∘ E.symm) θ)
        (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩)) = _
  apply sum_gateTrackRow
  intro q hq
  have hzero := hz (q ∘ E.symm) (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hq)
  rw [hzero, mul_zero]

end PEPSProofs.GaugeGrouping
