import PEPSProofs.AmplitudeFinitePowersRescale
import PEPSProofs.AmplitudeFinitePowersPeel

/-! Remove the single-site variance from each vertex of the old patch. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ProbabilityTheory QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {U S T : Finset V} {v : V}

theorem centered_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hf : Integrable F μ)
    (hs : Integrable (fun x ↦ F x ^ 2) μ) :
    Integrable (fun x ↦ (F x - 1) ^ 2) μ ∧
      (∫ x, (F x - 1) ^ 2 ∂μ) = (∫ x, F x ^ 2 ∂μ) - 2 * (∫ x, F x ∂μ) + 1 := by
  simp only [sub_sq, mul_one, one_pow]
  refine ⟨(hs.sub (hf.const_mul 2)).add (integrable_const _), ?_⟩
  rw [integral_add (hs.sub' (hf.const_mul 2)) (integrable_const _),
    integral_sub hs (hf.const_mul 2), integral_const_mul, integral_const, probReal_univ, one_smul]

theorem partition_one (A : Finset V) :
    (∫ x, partition A x ∂gaussianGraphLaw G D 1) = 1 := by
  have hi : Integrable (partition A) (gaussianGraphLaw G D 1) := by
    simpa only [pow_one] using (partition_moment (G := G) (D := D) A 1).1
  obtain ⟨hs, he⟩ := partition_energy (G := G) (D := D) A
  have h := (centered_square hi hs).2
  rw [(partition_variance A).2, he] at h
  linarith

theorem rescaled_mean (hv : v ∉ U) :
    (∫ x, rescaled (insert v U) {v} x ∂gaussianGraphLaw G D 1) = 1 := by
  have he := partition_radial (G := G) (D := D) hv 1
  simpa only [pow_one, partition_one, gaussianGraphSiteLaw, rowScale_mean,
    Finset.prod_const_one, one_mul] using he.symm

open TNLean.PEPS (TorusVertex torusGraph)
variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {A : Finset (TorusVertex L L)} {u : TorusVertex L L}

theorem singletonFactor_pos (D : ℕ) : 0 < singletonFactor D := by
  unfold singletonFactor
  positivity

theorem rescaled_square (hu : u ∉ A) :
    (∫ x, rescaled (insert u A) {u} x ^ 2 ∂gaussianGraphLaw TG D 1) =
      energy TG D (insert u A).powerset / singletonFactor D ^ A.card := by
  have he := partition_radial (G := TG) (D := D) hu 2
  rw [eq_div_iff (pow_ne_zero _ (singletonFactor_pos _).ne'), mul_comm,
    ← (partition_energy _).2, he]
  congr 1
  simp [gaussianGraphSiteLaw, rowScale_square, SiteIndex, TNLean.PEPS.card_torusIncidentEdge,
    singletonFactor, inv_pow]

theorem rescaled_variance (hu : u ∉ A) :
    let F := fun x : gaussianGraphSamples TG D 1 ↦ (rescaled (insert u A) {u} x - 1) ^ 2
    Integrable F (gaussianGraphLaw TG D 1) ∧ (∫ x, F x ∂gaussianGraphLaw TG D 1) =
      energy TG D (insert u A).powerset / singletonFactor D ^ A.card - 1 := by
  have hi : Integrable (rescaled (insert u A) {u}) (gaussianGraphLaw TG D 1) := by
    by_contra h
    exact one_ne_zero ((rescaled_mean hu).symm.trans (integral_undef h))
  have hs : Integrable (fun x ↦ rescaled (insert u A) {u} x ^ 2) (gaussianGraphLaw TG D 1) := by
    by_contra h
    have hp : 0 < energy TG D (insert u A).powerset := by
      have he := (partition_variance (G := TG) (D := D) (insert u A)).2
      have hn := integral_nonneg (f := fun x ↦ (partition (insert u A) x - 1) ^ 2)
        (μ := gaussianGraphLaw TG D 1)
        (fun x ↦ sq_nonneg (partition (insert u A) x - 1))
      linarith
    exact (div_pos hp (pow_pos (singletonFactor_pos D) _)).ne'
      ((rescaled_square hu).symm.trans (integral_undef h))
  obtain ⟨h, he⟩ := centered_square hi hs
  refine ⟨h, he.trans ?_⟩
  rw [rescaled_mean hu, rescaled_square hu]
  ring

end PEPSProofs.AmplitudeFinitePowers
