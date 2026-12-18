import PEPSProofs.CheckerboardNineHistory
import PEPSProofs.CheckerboardNineOrdinary
import PEPSProofs.CheckerboardNineSquare
import PEPSProofs.CheckerboardNineGrowth

/-! Reduce the integrated checkerboard comparison to the two-site moment on an actual cut. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open CheckerboardDirect (factor)
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

theorem core_pair {d : ℕ} [NeZero d] (hD : d ≤ D) (H : Finset V) (y : H → Fin 2) (B S C : Finset V)
    (hC : C ⊆ closedSupportNeighborhood G S) {k : ℝ} (h : Paid G D H y B ∅ C k) :
    let F := leafDensity (G := G) (D := D) H y B S C
    inversePair F H y B Finset.univ (Finset.univ \ C) 4 ≤
      ENNReal.ofReal k ^ (4 : ℕ) * (∫⁻ z, F z ∂gaussianGraphLaw G D 2) ^ (2 : ℕ) := by
  intro F
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hm : Measurable F := (bornSupportExteriorDensity_measurable _ _ _).mul
    (CheckerboardDirect.weight_measurable _ _ _ _ _ _ _)
  have he : deletionExteriorWeight D (C \ ∅) F := by
    rw [Finset.sdiff_empty]
    exact leaf_exterior ((NeZero.pos d).trans_le hD).ne' H y B S C hC
  have hpair := mul_le_mul' (ha F hm he) (hb F hm he)
  rw [Finset.sdiff_empty, mul_mul_mul_comm a] at hpair
  rw [sq (∫⁻ z, F z ∂gaussianGraphLaw G D 2)]
  exact hpair.trans (mul_le_mul' hab le_rfl)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem chosen_core (hD : 9 ≤ D) (hL : 4 ≤ L) (H : Finset TV) (y : H → Fin 2)
    (B S : Finset TV) (v : TV) (hv : v ∈ B) (hs : S ∈ exteriorRootComponents Γ B v)
    (hd : DimerBound Γ D H y B) :
    let W := closedSupportNeighborhood Γ S
    ∃ C : Finset TV, S ⊆ C ∧ C ⊆ W ∧
      (∀ u ∈ W \ C, readoutEightEarlierDegree Γ W u = 1) ∧
      Paid Γ D H y B ∅ C (seedCost D * coreFee C.card (supportBoundaryCount Γ C) (C ∩ H).card) := by
  intro W
  obtain ⟨P, ha, hb, _, _, hm, hu⟩ := exterior_square hD hL H y B S v hv hs
  have hx : Paid Γ D H y B ∅ P.sites (seedCost D) := ⟨_, _, hm, hu, seed_le hD⟩
  obtain ⟨T, o, hS, hW, hr, hall, h₁, h₂, hl⟩ :=
    after_square S (connected_of_mem_exteriorRootComponents _ hs) P ha hb
  refine ⟨P.sites ∪ T, hS, hW, hl, ?_⟩
  have ht := ordinary_order hD hd o hr h₁ h₂
  have hp := ordinary_perimeter H o hr hall torus_degree_four h₁ h₂
  refine hx.append (by omega) (Finset.empty_subset _) Finset.subset_union_left
    (ht.mono ?_) (seedCost_pos _).le
  simpa only [coreFee, orderFee, pow_zero, mul_one] using hp

/-- The two-site estimate is needed only on the histories and balls used in sampling. -/
def DimerInput (D : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)]
    (H : Finset (TorusVertex n n)) (y : H → Fin 2) (v : TorusVertex n n) (r : ℕ),
    checkerboardUseBall n r → v ∉ H →
    (∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(torusGraph n n).Adj x z) →
    DimerBound (torusGraph n n) D H y (torusPrefixBall v r)

theorem inverse_of_dimer (hD : 9 ≤ D) (hd : DimerInput D) : InverseBound D (seedCost D) := by
  intro n _ _ _ H y v r hr hf hK S hS
  have hn : 4 ≤ n := le_trans (by decide : 4 ≤ 100) hr.1
  have hv : v ∈ torusPrefixBall v r := by simp [torusPrefixBall]
  obtain ⟨C, hSC, hCW, hl, hc⟩ :=
    chosen_core hD hn H y (torusPrefixBall v r) S v hv hS (hd n H y v r hr hf hK)
  exact ⟨C, hSC, hCW, hl, core_pair hD H y (torusPrefixBall v r) S C hCW hc⟩

theorem joint_of_dimer (hD : 9 ≤ D) (hd : DimerInput D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n D 2
          {v | checkerboardSevenBlack he phase v = true} C β := by
  exact joint_of_inverse hD (seedCost_pos D) (inverse_of_dimer hD hd)

end PEPSProofs.ReadoutBorn.CheckerboardNine
