import PEPSProofs.GaussianSite
import QICLean.Probability.IndependentCovariance
import TNLean.PEPS.Defs

/-!
# Distinct-support orthogonality in `lem:support`

Global ket and bra assignments range over the same finite type. At each site
an assignment restricts to its virtual multi-index. This represents the
paper's identification of virtual indices on each bond. The off-diagonal
moment vanishes for every such restriction, regardless of the graph geometry.
-/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

namespace PEPSProofs

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
variable {I : V → Type*} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]

/-- A site contributes the centered Gaussian double tensor on the support
and the identity outside the support. -/
noncomputable def supportEntry (p : V → ℕ) (S : Finset V) (v : V) (i j : I v)
    (x : Sample (Fin (p v) × I v)) : ℂ :=
  if v ∈ S then gaussianSiteEntry (p v) i j x - delta i j else delta i j

/-- The normalized contraction of one support term. `restrict` maps a global
edge assignment to its incident labels, and `normalization` is `D⁻|E|` in the paper. -/
noncomputable def supportWeight (p : V → ℕ) (restrict : (v : V) → K → I v)
    (normalization : ℂ) (S : Finset V) (x : (v : V) → Sample (Fin (p v) × I v)) : ℂ :=
  normalization * ∑ a : K × K, ∏ v : V, supportEntry p S v (restrict v a.1) (restrict v a.2) (x v)

omit [Fintype V] in
private theorem memLp_supportEntry (p : V → ℕ) (hp : ∀ v, 0 < p v)
    (S : Finset V) (v : V) (i j : I v) :
    MemLp (fun x ↦ supportEntry p S v i j x) 2 (law (Fin (p v) × I v)) := by
  by_cases hv : v ∈ S
  · simpa only [supportEntry, hv, ite_true, gaussianSiteEntry_sub_delta (hp v)] using
      memLp_sampleAverage (p v) i j
  · simpa only [supportEntry, hv, ite_false] using
      (memLp_const (μ := law (Fin (p v) × I v)) (p := 2) (delta i j))

/-- The `S ≠ T` case of `eq:supportmoment` under the original product law.
The integrability needed to distribute the finite contraction sums follows
from the Gaussian estimates, and independence is realized by `Measure.pi`. -/
theorem supportWeight_distinct_covariance (p : V → ℕ) (hp : ∀ v, 0 < p v)
    (restrict : (v : V) → K → I v) (normalization : ℂ) (S T : Finset V) (hst : S ≠ T) :
    (∫ x, supportWeight p restrict normalization S x *
      star (supportWeight p restrict normalization T x)
      ∂Measure.pi (fun v ↦ law (Fin (p v) × I v))) = 0 := by
  let μ : (v : V) → Measure (Sample (Fin (p v) × I v)) := fun v ↦ law (Fin (p v) × I v)
  let f (a : K × K) (v : V) := supportEntry p S v (restrict v a.1) (restrict v a.2)
  let g (b : K × K) (v : V) := supportEntry p T v (restrict v b.1) (restrict v b.2)
  let entry (a b : K × K) (x : (v : V) → Sample (Fin (p v) × I v)) :=
    (∏ v, f a v (x v)) * star (∏ v, g b v (x v))
  have hi (a b : K × K) : Integrable (entry a b) (Measure.pi μ) := by
    apply IndependentCovariance.integrable_product_mul_conj
    intro v
    exact (memLp_supportEntry p hp S v _ _).integrable_mul (memLp_supportEntry p hp T v _ _).star
  have hzero (a b : K × K) : (∫ x, entry a b x ∂Measure.pi μ) = 0 := by
    change (∫ x, (∏ v, f a v (x v)) * star (∏ v, g b v (x v)) ∂Measure.pi μ) = 0
    rw [IndependentCovariance.integral_product_mul_conj]
    have hex : ∃ v, ¬ (v ∈ S ↔ v ∈ T) := by
      by_contra! h
      exact hst (Finset.ext h)
    obtain ⟨v, hv⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp only [f, g, μ, supportEntry]
    by_cases hs : v ∈ S <;> by_cases ht : v ∈ T
    · exact (hv (iff_of_true hs ht)).elim
    · simp only [hs, ht, ite_true, ite_false, Complex.star_def, conj_delta]
      rw [integral_mul_const, gaussianSite_centered_mean (hp v), zero_mul]
    · simp only [hs, ht, ite_true, ite_false, Complex.star_def]
      rw [integral_const_mul, integral_conj, gaussianSite_centered_mean (hp v), map_zero, mul_zero]
    · exact (hv (iff_of_false hs ht)).elim
  have expand (x : (v : V) → Sample (Fin (p v) × I v)) :
      supportWeight p restrict normalization S x * star (supportWeight p restrict normalization T x) =
        (normalization * star normalization) * ∑ a : K × K, ∑ b : K × K, entry a b x := by
    unfold supportWeight
    rw [star_mul', star_sum]
    change (normalization * ∑ a : K × K, ∏ v, f a v (x v)) *
        (star normalization * ∑ b : K × K, star (∏ v, g b v (x v))) = _
    rw [mul_mul_mul_comm, Fintype.sum_mul_sum]
  simp_rw [expand, integral_const_mul]
  change ((normalization * star normalization) *
    ∫ x, ∑ a : K × K, ∑ b : K × K, entry a b x ∂Measure.pi μ) = 0
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b))]
  simp_rw [integral_finsetSum _ (fun b _ ↦ hi _ b), hzero, Finset.sum_const_zero, mul_zero]

section Graph

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- Global bond assignments specialize the support term to TNLean's simple graph
and incident-edge indexing. -/
noncomputable def graphSupportWeight (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : ℕ) (p : W → ℕ) (S : Finset W)
    (x : (v : W) → Sample (Fin (p v) × (TNLean.PEPS.IncidentEdge G v → Fin D))) : ℂ :=
  supportWeight p (fun v (η : ManyBody.Edge G → Fin D) (e : TNLean.PEPS.IncidentEdge G v) ↦ η e.1)
    (((D : ℂ) ^ Fintype.card (ManyBody.Edge G))⁻¹) S x

/-- Orthogonality of the paper's normalized `Y_S` and `Y_T` on a finite graph. -/
theorem graphSupportWeight_distinct_covariance (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : ℕ) (p : W → ℕ) (hp : ∀ v, 0 < p v) (S T : Finset W) (hst : S ≠ T) :
    (∫ x, graphSupportWeight G D p S x * star (graphSupportWeight G D p T x)
      ∂Measure.pi (fun v ↦ law (Fin (p v) × (TNLean.PEPS.IncidentEdge G v → Fin D)))) = 0 :=
  supportWeight_distinct_covariance p hp
    (fun v (η : ManyBody.Edge G → Fin D) (e : TNLean.PEPS.IncidentEdge G v) ↦ η e.1)
    (((D : ℂ) ^ Fintype.card (ManyBody.Edge G))⁻¹) S T hst

end Graph

end PEPSProofs
