import PEPSProofs.GraphPartial
import PEPSProofs.PrefixRadius
import PEPSProofs.TorusPrefixGeometry

/-! The actual row-major ratio estimator from `thm:A` and its exact fallback.
The transfer algorithm and the probabilistic readout estimates are separate lemmas. -/

open MeasureTheory ManyBody
open TNLean.PEPS (torusGraph TorusVertex)

namespace PEPSProofs

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

abbrev SquareTorusRows (L D p : ℕ) [NeZero L] [Fact (1 < L)] :=
  SiteRows (torusGraph L L) D p

noncomputable def torusWeightScale (L D p : ℕ) [NeZero L] [Fact (1 < L)] : ℝ :=
  (p : ℝ) ^ (L * L) * (D : ℝ) ^ Fintype.card (Edge (torusGraph L L))

noncomputable def torusFullWeight (A : SquareTorusRows L D p) : ℝ :=
  torusWeightScale L D p * partialContraction A Finset.univ

theorem torusFullWeight_eq_graphSquaredNorm (A : SquareTorusRows L D p)
    (hp : p ≠ 0) (hD : D ≠ 0) : torusFullWeight A = graphSquaredNorm A := by
  rw [graphSquaredNorm_eq_partialContraction A hp hD, torusFullWeight, torusWeightScale]
  simp [TorusVertex]

/-- Single-site readout defined by the ratio of the two identity-background
contractions. The finite environment trace identity is in GraphInsertion. -/
noncomputable def torusReadout (A : SquareTorusRows L D p) (v : TorusVertex L L)
    (U : Finset (TorusVertex L L)) : ℝ :=
  partialContraction A (insert v U) / partialContraction A U

noncomputable def torusPrefixRatio (A : SquareTorusRows L D p) (i : Fin (L * L)) : ℝ :=
  torusReadout A ((rowMajorIndex L).symm i) (rowMajorPrefix L i)

noncomputable def torusLocalRatio (A : SquareTorusRows L D p) (i : Fin (L * L)) (r : ℕ) : ℝ :=
  torusReadout A ((rowMajorIndex L).symm i) (localRowMajorPrefix i r)

/-- On a small enough ball the estimator multiplies the locally truncated
ratios. At the cutoff it returns the full contraction. -/
noncomputable def torusPrefixEstimate (A : SquareTorusRows L D p) (r : ℕ) : ℝ :=
  if useLocalPrefix L r then
    torusWeightScale L D p * ∏ i : Fin (L * L), torusLocalRatio A i r
  else torusFullWeight A

theorem torusPrefix_telescopes (A : SquareTorusRows L D p) (hD : D ≠ 0)
    (hprefix : ∀ U, partialContraction A U ≠ 0) :
    torusWeightScale L D p * (∏ i : Fin (L * L), torusPrefixRatio A i) = torusFullWeight A := by
  rw [torusFullWeight, ← rowMajorPrefix_full L]
  simp only [torusPrefixRatio, torusReadout, ← rowMajorPrefix_succ]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦
    partialContraction A (rowMajorPrefix L (i + 1)) / partialContraction A (rowMajorPrefix L i))]
  exact cavity_telescoping (fun i ↦ partialContraction A (rowMajorPrefix L i)) _ _
    (by rw [rowMajorPrefix_zero]; exact partialContraction_empty A hD)
    (fun i _ ↦ hprefix (rowMajorPrefix L i))

/-- The probability reduction for the actual torus estimator, at the exact
integer radius from the paper. The named mean bound is the place where the
Gaussian log-probe is applied to actual-prefix locality. -/
theorem torusPrefixEstimate_probability_reduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → SquareTorusRows L D p)
    (hD : 0 < D) (hp : 0 < p) {K β ε η : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η)
    (hpositive : ∀ᵐ x ∂μ, ∀ U, 0 < partialContraction (A x) U)
    (hsite : let r := prefixRadius (L * L) K β ε η
      useLocalPrefix L r = true → ∀ i : Fin (L * L),
        Integrable (fun x ↦ |Real.log (torusLocalRatio (A x) i r) -
          Real.log (torusPrefixRatio (A x) i)|) μ ∧
        (∫ x, |Real.log (torusLocalRatio (A x) i r) - Real.log (torusPrefixRatio (A x) i)| ∂μ) ≤
          K * ((4 * (r : ℝ) + 4) * Real.exp (-β * r))) :
    let r := prefixRadius (L * L) K β ε η
    μ.real {x | |torusPrefixEstimate (A x) r - torusFullWeight (A x)| >
      ε * torusFullWeight (A x)} ≤ η := by
  let r := prefixRadius (L * L) K β ε η
  change μ.real {x | |torusPrefixEstimate (A x) r - torusFullWeight (A x)| >
      ε * torusFullWeight (A x)} ≤ η
  have hscale : 0 < torusWeightScale L D p := by
    unfold torusWeightScale
    positivity
  by_cases hlocal : useLocalPrefix L r = true
  · have hn : 0 < L * L := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
    let _ : Nonempty (Fin (L * L)) := ⟨⟨0, hn⟩⟩
    have hpos : ∀ᵐ x ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin (L * L))),
        0 < torusPrefixRatio (A x) i ∧ 0 < torusLocalRatio (A x) i r := by
      filter_upwards [hpositive] with x hx i _
      exact ⟨div_pos (hx _) (hx _), div_pos (hx _) (hx _)⟩
    have hgoal := cavity_product_relative_error_at_radius μ
      (Finset.univ : Finset (Fin (L * L))) Finset.univ_nonempty
      (fun i x ↦ torusPrefixRatio (A x) i) (fun i x ↦ torusLocalRatio (A x) i r)
      (torusWeightScale L D p) ε η K β r hscale hε hη hK hβ (by positivity)
      (by simpa only [Finset.card_univ, Fintype.card_fin] using
        prefixRadius_ge_threshold (L * L) K β ε η)
      hpos (fun i _ ↦ (hsite hlocal i).1) (fun i _ ↦ (hsite hlocal i).2)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans hgoal
    filter_upwards [hpositive] with x hx
    simp only [torusPrefixEstimate, hlocal, ite_true,
      torusPrefix_telescopes (A x) hD.ne' (fun U ↦ (hx U).ne')]
    exact le_rfl
  · have hzero :
        {x | |torusPrefixEstimate (A x) r - torusFullWeight (A x)| >
          ε * torusFullWeight (A x)} = ∅ := by
      ext x
      have hF : 0 ≤ torusFullWeight (A x) :=
        mul_nonneg hscale.le (partialContraction_nonneg (A x) _)
      simp [torusPrefixEstimate, hlocal, not_lt.mpr (mul_nonneg hε.le hF)]
    rw [hzero, measureReal_empty]
    exact hη.le

end PEPSProofs
