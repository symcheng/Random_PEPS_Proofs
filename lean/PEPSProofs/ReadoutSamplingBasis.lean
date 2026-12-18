import PEPSProofs.ReadoutBasis
import PEPSProofs.ReadoutSamplingTheorem

/-! The counted sampler for any prespecified local projective bases. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV)
open TorusArithmetic (dot run_dot materialize run_materialize)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Basis (L : ℕ) := TorusVertex L L → Matrix.unitaryGroup (Fin 2) ℂ
private abbrev BasisEntry (L D : ℕ) [NeZero L] [Fact (1 < L)] :=
  (v : TorusVertex L L) × (Fin 2 × SiteIndex (torusGraph L L) D v)

/-- Store the two rotated rows at every input site. -/
def basisRowsArithmetic (W : Basis L) (A : SquareTorusRows L D 2) : Arithmetic (SquareTorusRows L D 2) := do
  let entries ← materialize (fun x : BasisEntry L D ↦
    dot (fun b ↦ (W x.1 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 b) (fun b ↦ A x.1 b x.2.2))
  pure fun v a i ↦ entries ⟨v, a, i⟩

def basisRowsCount (L D : ℕ) : ℕ := 8 * (L * L) * D ^ 4

theorem run_basisRowsArithmetic (W : Basis L) (A : SquareTorusRows L D 2) :
    (basisRowsArithmetic W A).run = (basisRows W A, Multiplicative.ofAdd (basisRowsCount L D)) := by
  have hentry (x : BasisEntry L D) :
      (dot (fun b ↦ (W x.1 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 b) (fun b ↦ A x.1 b x.2.2)).run =
        (basisRows W A x.1 x.2.1 x.2.2, Multiplicative.ofAdd 4) :=
    run_dot _ _
  have hcard (v : TorusVertex L L) : Fintype.card (SiteIndex (torusGraph L L) D v) = D ^ 4 := by
    let e : SiteIndex (torusGraph L L) D v ≃ (Fin 4 → Fin D) :=
      (torusIncidentLegEquiv v).symm.arrowCongr (Equiv.refl (Fin D))
    simpa using Fintype.card_congr e
  rw [basisRowsArithmetic, run_bind, run_materialize _ _ hentry, run_pure]
  refine Prod.ext (by rfl) ?_
  simp only [BasisEntry, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hcard,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TorusVertex, ZMod.card]
  change (L * L * (2 * D ^ 4)) * 4 + 0 = basisRowsCount L D
  unfold basisRowsCount
  ring

/-- Rotate the input once in the requested bases, then apply the counted
ball sampler to those same stored rows. -/
def countedReadoutSampleInBasis {k : ℕ} (W : Basis L) (A : SquareTorusRows L D 2) (q : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) (u : Fin k → unitInterval) : Arithmetic (Fin k → Fin 2) := do
  let rotated ← basisRowsArithmetic W A
  countedReadoutSample rotated q e R u

theorem run_countedReadoutSampleInBasis {k : ℕ} (W : Basis L) (A : SquareTorusRows L D 2) (q : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) (u : Fin k → unitInterval) :
    (countedReadoutSampleInBasis W A q e R u).run =
      ((countedReadoutSample (basisRows W A) q e R u).run.1,
        Multiplicative.ofAdd (basisRowsCount L D) * (countedReadoutSample (basisRows W A) q e R u).run.2) := by
  rw [countedReadoutSampleInBasis, run_bind, run_basisRowsArithmetic]

def countedReadoutMassInBasis {k : ℕ} (W : Basis L) (A : SquareTorusRows L D 2) (q : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) (s : Fin k → Fin 2) : ℝ :=
  (Measure.pi (fun _ : Fin k ↦ (volume : Measure unitInterval))).real
    {u | (countedReadoutSampleInBasis W A q e R u).run.1 = s}

theorem countedReadoutMassInBasis_eq {k : ℕ} (W : Basis L) (A : SquareTorusRows L D 2) (q : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) :
    countedReadoutMassInBasis W A q e R = countedReadoutMass (basisRows W A) q e R := by
  funext s
  simp only [countedReadoutMassInBasis, run_countedReadoutSampleInBasis, countedReadoutMass]

omit [Fact (2 < L)] in
/-- An input event defined in fixed measurement coordinates has exactly the
same probability as that event in the standard coordinates. -/
theorem basisRows_measureReal {E : SquareTorusRows L D 2 → Prop} (W : Basis L) :
    let G := torusGraph L L
    (gaussianGraphLaw G D 2).real {x | E (basisRows W (gaussianGraphRows x))} =
      (gaussianGraphLaw G D 2).real {x | E (gaussianGraphRows x)} := by
  intro G
  simp_rw [← gaussianGraphRows_basisSample W]
  exact congrArg ENNReal.toReal
    ((basisSample_measurePreserving (G := G) (D := D) W).measure_preimage_emb
      (basisSample (G := G) (D := D) W).measurableEmbedding {x | E (gaussianGraphRows x)})

/-- The same accuracy bound holds in the requested bases. The cost adds
only the explicit one-time rotation of the input rows. -/
theorem countedReadoutSampler_basis_transfer {k : ℕ} (W : Basis L) (q ε η : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) (K : ℝ)
    (hcost : ∀ A : SquareTorusRows L D 2, ∀ u : Fin k → unitInterval,
      ((countedReadoutSample A q e R u).run.2.toAdd : ℝ) ≤ K)
    (hprob : (gaussianGraphLaw (torusGraph L L) D 2).real {x |
      ε < finiteTV (orderedHistoryProbability (gaussianGraphRows x) q e) (countedReadoutMass (gaussianGraphRows x) q e R)} ≤ η) :
    (∀ A : SquareTorusRows L D 2, ∀ u : Fin k → unitInterval,
      ((countedReadoutSampleInBasis W A q e R u).run.2.toAdd : ℝ) ≤ basisRowsCount L D + K) ∧
    (gaussianGraphLaw (torusGraph L L) D 2).real {x |
      ε < finiteTV (orderedHistoryProbability (basisRows W (gaussianGraphRows x)) q e)
        (countedReadoutMassInBasis W (gaussianGraphRows x) q e R)} ≤ η := by
  constructor
  · intro A u
    rw [run_countedReadoutSampleInBasis]
    change ((basisRowsCount L D + (countedReadoutSample (basisRows W A) q e R u).run.2.toAdd : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    exact add_le_add_right (hcost _ _) _
  · simp_rw [countedReadoutMassInBasis_eq]
    rw [basisRows_measureReal W (E := fun A ↦ ε < finiteTV (orderedHistoryProbability A q e)
      (countedReadoutMass A q e R))]
    exact hprob

/-- Any fixed measurement bases in the finite row `D ≥ 16`, `q ≥ 1/16`. -/
theorem sixteen_countedReadoutSamplerInBasis {q : ℝ} (hD : 16 ≤ D) (hq : 1 / 16 ≤ q) (hq₁ : q ≤ 1 / 2) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (k : ℕ) (_hk : 0 < k) (e : Fin k ↪ TorusVertex L L) (W : Basis L) {ε η : ℝ},
        0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
        let R := prefixRadius k C (2 * β) ε η
        let a := 2 * 16 * Real.log D / (2 * β)
        (∀ A : SquareTorusRows L D 2, ∀ u : Fin k → unitInterval,
          ((countedReadoutSampleInBasis W A q e R u).run.2.toAdd : ℝ) ≤
            basisRowsCount L D + (37 * (D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor C (2 * β) ^ a) *
              (k : ℝ) * ((k : ℝ) / (ε * η)) ^ a) ∧
        (gaussianGraphLaw (torusGraph L L) D 2).real {x |
          ε < finiteTV (orderedHistoryProbability (basisRows W (gaussianGraphRows x)) q e)
            (countedReadoutMassInBasis W (gaussianGraphRows x) q e R)} ≤ η := by
  obtain ⟨C, β, hC, hβ, hGuarantee⟩ := sixteen_countedReadoutSampler (L := L) hD hq hq₁
  refine ⟨C, β, hC, hβ, fun k hk e W ε η hε hε₁ hη hη₁ ↦ ?_⟩
  exact countedReadoutSampler_basis_transfer W q ε η e _ _
    (hGuarantee k hk e hε hε₁ hη hη₁).1 (hGuarantee k hk e hε hε₁ hη hη₁).2

end PEPSProofs.ReadoutBorn
