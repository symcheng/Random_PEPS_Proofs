import PEPSProofs.CheckerboardNineActive
import PEPSProofs.CheckerboardNineNative

/-! Fixed and adaptive Born sampling on either checkerboard color at p = 2 and D ≥ 9. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory Matrix ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal
open FrontierFive.Cut ReadoutGraphDimer

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

attribute [local instance] closedDimerBoundaryFintype openDimerBoundaryFintype
  openDimerBoundaryProductFintype endpointClosedFintype endpointOpenFintype
  endpointOpenConfigFintype endpointClosedConfigFintype endpointGaussianFintype ratioEndpointPhysicalFintype

open CheckerboardDirect (factor)

theorem active_cut (hD : 0 < D) : ActiveCut G D := by
  intro H y B R P S i j hb hr _ _ _ _ hc hd hf E hE he
  let U := B ∩ (Finset.univ \ R)
  have hu : P.sites ⊆ U := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨hb hv, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h ↦ Finset.disjoint_left.mp hr h hv⟩⟩
  have ht : B ∩ (Finset.univ \ (R ∪ P.sites)) = U \ P.sites := by
    ext v
    simp [U, and_assoc]
  have hW : deletionExteriorWeight D P.sites E := by
    apply deletionExteriorWeight_mono _ he
    intro v hv
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ hv, fun h ↦ Finset.disjoint_left.mp hr h hv⟩
  have h := native_moment hD H y P S U hu (fun e he v hv hvU ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvU).2).2 (hf e he v hv))
  have h₁ : Fintype.card (P.EndpointClosedConfig 0 S D) = D ^ i := by
    simp [EndpointClosedConfig, hc]
  have h₂ : Fintype.card (P.EndpointClosedConfig 1 S D) = D ^ j := by
    simp [EndpointClosedConfig, hd]
  rw [h₁, h₂] at h
  refine readoutCut_weighted_bound P.sites (factor H y B _ _ 4) E
    (bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _) hE hW _ ?_
  filter_upwards [h] with w hw
  refine (le_of_eq (lintegral_congr ?_)).trans hw
  intro x
  rw [CheckerboardDirect.factor_eq, ht]

theorem dimer_input (hD : 9 ≤ D) : DimerInput D := by
  apply input_of_active hD
  intro n _ _ _ _
  exact active_cut (by omega)

open TNLean.PEPS (TorusVertex torusGraph)

theorem joint_independent (hD : 9 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (color : Set (TorusVertex n n)),
        (∀ u ∈ color, ∀ w ∈ color, ¬(torusGraph n n).Adj u w) →
        CheckerboardJointGuarantee n D 2 color C β := by
  exact joint_independent_of_inverse hD (seedCost_pos D) (inverse_of_dimer hD (dimer_input hD))

/-- The p = 2, D ≥ 9 branch of ext:thm:checkerboardsixqubits. The same constants
work for every even torus of side at least four and either checkerboard color. -/
theorem joint (hD : 9 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n D 2
          {v | checkerboardSevenBlack he phase v = true} C β := by
  exact joint_of_dimer hD (dimer_input hD)

end PEPSProofs.ReadoutBorn.CheckerboardNine
