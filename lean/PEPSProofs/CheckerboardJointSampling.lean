import PEPSProofs.CheckerboardBallHistory
import PEPSProofs.CheckerboardStoppedBorn

/-! Joint guarantee for fixed orders and for adaptive sampling. Both
variants use the same radius. A fixed family of bases is rotated only once. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn
open SequentialSampling (finiteTV recordMass)

variable {L D p m : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

/-- The full stopped transcript under the original Gaussian law, with the actual
unit-interval execution of the counted sampler. -/
def CheckerboardCountedGuarantee (D : ℕ) {m : ℕ} {color : Set TV}
    (Q : CheckerboardAdaptiveProtocol TV p m color) (C β ε η : ℝ) : Prop :=
  let G := torusGraph L L
  let μ := gaussianGraphLaw G D p
  let N := L * L
  let θ := Real.exp (-β)
  let K := C * Real.exp β
  let r := sharpSparseSamplingRadius L 1 1 K θ ε η
  let a := 32 * Real.log D / β
  let P (z : gaussianGraphSamples G D p) :=
    checkerboardStoppedBorn Q (gaussianGraphRows z)
  let R (z : gaussianGraphSamples G D p) (s : Σ t : Fin (m + 1), Fin t.val → Fin p) :=
    (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).real
      {u | (Q.countedRun (gaussianGraphRows z) r u).run.1 = s}
  μ.real {z | ε < finiteTV (P z) (R z)} ≤ η ∧
    (r : ℝ) ≤ 1 + 2 / β * Real.log (prefixRadiusFactor K β * (N : ℝ) ^ 2 / (ε * η)) ∧
    ∀ (A : SquareTorusRows L D p) u, ((Q.countedRun A r u).run.2.toAdd : ℝ) ≤
      (m : ℝ) * (denseBathBasisRowsCount L D p + p * ((3 * p + 10) *
        (((D : ℝ) ^ (824 : ℕ) * prefixRadiusFactor K β ^ a) *
          ((N : ℝ) ^ 2 / (ε * η)) ^ a) + 4))

/-- This last step also applies in smaller dimensions given only a bound
on the true-history TV for the chosen color. -/
theorem checkerboard_counted_of_step (hD : 2 ≤ D) {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) {color : Set TV}
    {m : ℕ} (Q : CheckerboardAdaptiveProtocol TV p m color) (hm : m ≤ L * L)
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs : ∀ r, checkerboardUseBall L r →
      CheckerboardBallStepBound L D p color r (C * Real.exp (-β) ^ r)) :
    CheckerboardCountedGuarantee D Q C β ε η := by
  obtain ⟨hprob, hcost⟩ := Q.countedRun_of_exponential_error hD hm hC hβ hε hε₁ hη hη₁
    (hs _)
  refine ⟨le_trans ?_ hprob, hcost⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [checkerboardStoppedBorn_ae Q (by omega : D ≠ 0)] with z hz h
  simpa only [hz] using h

omit [NeZero p] in
theorem checkerboard_record_id (w : (Fin m → Fin p) → ℝ) :
    recordMass id w = w := by
  funext h
  simp [recordMass, Finset.sum_filter]

def CheckerboardFixedGuarantee (D : ℕ) (e : Fin m ↪ TV)
    (b : TV → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p))) (C β ε η : ℝ) : Prop :=
  let μ := gaussianGraphLaw (TG) D p
  let K := C * Real.exp β
  let N := L * L
  let r := sharpSparseSamplingRadius L 1 1 K (Real.exp (-β)) ε η
  let a := 32 * Real.log D / β
  let ν := Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)
  let Run (A : SquareTorusRows L D p) (u : Fin m → unitInterval) :=
    (countedCheckerboardTranscriptInBasis b A e r u).run
  μ.real {z | ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
    (fun h ↦ ν.real {u | (Run (gaussianGraphRows z) u).1 = h})} ≤ η ∧
    (r : ℝ) ≤ 1 + 2 / β * Real.log (prefixRadiusFactor K β * (N : ℝ) ^ 2 / (ε * η)) ∧
    ∀ A u, ((Run A u).2.toAdd : ℝ) ≤ denseBathBasisRowsCount L D p +
      (m : ℝ) * p * ((3 * p + 10) *
        (((D : ℝ) ^ (824 : ℕ) * prefixRadiusFactor K β ^ a) *
          ((N : ℝ) ^ 2 / (ε * η)) ^ a) + 4)

theorem checkerboard_fixed_of_step (hD : 2 ≤ D) {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) {color : Set TV}
    (e : Fin m ↪ TV) (he : ∀ i, e i ∈ color)
    (b : TV → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)))
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs : ∀ r, checkerboardUseBall L r →
      CheckerboardBallStepBound L D p color r (C * Real.exp (-β) ^ r)) :
    CheckerboardFixedGuarantee D e b C β ε η := by
  let r := sharpSparseSamplingRadius L 1 1 (C * Real.exp β) (Real.exp (-β)) ε η
  have hpr (i : Fin m) :
      (↑(reportedSites (sharpOrderedPrefix e i.isLt.le)) : Set TV) ⊆ color := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact he (j.castLE i.isLt.le)
  have hstep (huse : checkerboardUseBall L r) (i : Fin m) :
      let H := reportedSites (sharpOrderedPrefix e i.isLt.le)
      (∫ z, ∑ h : H → Fin p, checkerboardFrozenHistoryError (gaussianGraphRows z)
        H h (e i) (torusPrefixBall (e i) r) ∂gaussianGraphLaw (TG) D p) ≤
        C * Real.exp (-β) ^ r := by
    have hi := hs r huse _ _ (hpr i) (he i) (checkerboardPrefix_fresh e i.isLt)
    rw [checkerboardBallMask, ite_eq_left huse] at hi
    exact hi
  have hstd := countedCheckerboardTranscript_of_exponential_error
    (p := p) e id hD hC hβ hε hε₁ hη hη₁ hstep
  obtain ⟨hbad, hr, hcost⟩ := hstd
  obtain ⟨hprob, hcount⟩ := countedCheckerboardTranscript_basis_transfer (D := D) b e id r
    (ε := ε) (η := η) hbad hcost
  simp only [checkerboard_record_id] at hprob
  exact ⟨hprob, hr, hcount⟩

/-- The two quantifiers in ext:thm:checkerboardsixqubits, at one size and
one color. A fixed order includes the empty subset and the full color. -/
def CheckerboardJointGuarantee (L D p : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    [NeZero p] (color : Set (TorusVertex L L)) (C β : ℝ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
    (∀ m (e : Fin m ↪ TorusVertex L L), (∀ i, e i ∈ color) →
      ∀ b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)),
        CheckerboardFixedGuarantee D e b C β ε η) ∧
    (∀ m, m ≤ L * L → ∀ Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color,
      CheckerboardCountedGuarantee D Q C β ε η)

theorem checkerboard_joint_of_step (hD : 2 ≤ D) {C β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) {color : Set TV}
    (hs : ∀ r, checkerboardUseBall L r →
      CheckerboardBallStepBound L D p color r (C * Real.exp (-β) ^ r)) :
    CheckerboardJointGuarantee L D p color C β := by
  intro ε η hε hε₁ hη hη₁
  exact ⟨fun _ e he b ↦ checkerboard_fixed_of_step hD hC hβ e he b hε hε₁ hη hη₁ hs,
    fun _ hm Q ↦ checkerboard_counted_of_step hD hC hβ Q hm hε hε₁ hη hη₁ hs⟩

/-- Unconditional parameter ranges. The independent-set packing bound
covers D ≥ 13 and the certified rows below it. For L < 100 we use the
exact fallback, whose cost is already included in both bounds. -/
theorem checkerboard_joint_sampling (hp : 1 < p) (hD : 6 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], CheckerboardContourRange D p ∨ L < 100 →
        ∀ (hEven : 2 ∣ L) (phase : ZMod 2),
          CheckerboardJointGuarantee L D p
            {v | checkerboardSevenBlack hEven phase v = true} C β := by
  by_cases hd : CheckerboardContourRange D p
  · obtain ⟨C, β, hC, hβ, decay⟩ := checkerboardDecay_of_denseBath hp hd
    have hB := ballShellCost_pos β
    have hp' : 0 < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
    refine ⟨2 * p * (C * ballShellCost β), β / 2, by positivity, by positivity, ?_⟩
    intro L _ _ _ _ hEven phase
    apply checkerboard_joint_of_step (by omega) (by positivity) (by positivity)
    intro r _
    apply checkerboardBallStepBound_of_decay (by omega) _ _ hC hβ decay r
    intro u hu w hw he
    exact checkerboardSevenBlack_adj hEven phase he
      ((show checkerboardSevenBlack hEven phase u = true from hu).trans
        (show checkerboardSevenBlack hEven phase w = true from hw).symm)
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  intro L _ _ _ hL hEven phase
  apply checkerboard_joint_of_step (by omega) zero_lt_one zero_lt_one
  intro r hr
  exact ((not_lt.mpr hr.1) (hL.resolve_left hd)).elim

end PEPSProofs.ReadoutBorn
