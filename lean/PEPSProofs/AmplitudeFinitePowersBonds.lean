import PEPSProofs.AmplitudeFinitePowersSwap
import PEPSProofs.AmplitudeFinitePowersTorus
import TNLean.PEPS.TorusNativeOrientation

/-! Exact bond-support formula and perimeter decay of the random patch coefficients. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

def endpoints (F : Finset (Edge G)) : Finset V :=
  F.biUnion fun e ↦ {e.val.1, e.val.2}

omit [Fintype V] [DecidableRel G.Adj] in
theorem endpoints_subset {F : Finset (Edge G)} {S : Finset V} :
    endpoints F ⊆ S ↔ ∀ e ∈ F, e.val.1 ∈ S ∧ e.val.2 ∈ S := by
  simp [endpoints, Finset.biUnion_subset_iff_forall_subset, Finset.insert_subset_iff]

omit [NeZero D] in
theorem edgeCountWeight_eq (S : Finset V) :
    edgeCountWeight G D S =
      ∑ F : Finset (Edge G) with endpoints F ⊆ S, ((D : ℝ) ^ 2 - 1) ^ F.card := by
  have hs : (Finset.univ.filter (fun F : Finset (Edge G) ↦ endpoints F ⊆ S)) =
      (wickInteriorEdges G G S).powerset := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, endpoints_subset, Finset.mem_powerset]
    exact ⟨fun h e he ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h e he).1, (h e he).2, e.property.2⟩,
      fun h e he ↦ ⟨(Finset.mem_filter.mp (h he)).2.1, (Finset.mem_filter.mp (h he)).2.2.1⟩⟩
  rw [hs]
  have he := Finset.prod_add_one (f := fun _ : Edge G ↦ (D : ℝ) ^ 2 - 1) (wickInteriorEdges G G S)
  simpa only [sub_add_cancel, Finset.prod_const, ← pow_mul, edgeCountWeight] using he

theorem randomCoeff_second (A : Finset V) :
    (∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw G D 1) =
      (∑ F : Finset (Edge G) with endpoints F = A, ((D : ℝ) ^ 2 - 1) ^ F.card) /
        ∏ v ∈ A, (siteSize G D v + 1 : ℝ) := by
  rw [randomCoeff_second_transform, patchCoeff_eq_sum_exact_support (edgeCountWeight G D)
    A Finset.univ endpoints (fun F ↦ ((D : ℝ) ^ 2 - 1) ^ F.card) (fun B _ ↦ edgeCountWeight_eq B)]

theorem randomCoeff_boundary (A : Finset V) :
    (∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw G D 1) ≤
      (D : ℝ)⁻¹ ^ supportBoundaryCount G A := by
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast NeZero.one_le
  have hw : 0 ≤ (D : ℝ) ^ 2 - 1 := by nlinarith
  have hp : (∏ v ∈ A, (siteSize G D v : ℝ)) =
      edgeCountWeight G D A * (D : ℝ) ^ supportBoundaryCount G A := by
    apply Complex.ofReal_injective
    simpa only [edgeCountWeight, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_natCast, Complex.ofReal_pow] using site_sizes (G := G) (D := D) A
  rw [randomCoeff_second, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun v _ ↦ Nat.cast_nonneg (α := ℝ) (siteSize G D v))
    (fun v (_ : v ∈ A) ↦ le_add_of_nonneg_right zero_le_one))
  rw [hp, edgeCountWeight_eq]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
  · intro F hF
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.subset⟩
  · exact fun _ _ _ ↦ pow_nonneg hw _

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem torus_second (A : Finset (TorusVertex L L)) :
    (∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw (torusGraph L L) D 1) =
      (∑ F : Finset (Edge (torusGraph L L)) with endpoints F = A, ((D : ℝ) ^ 2 - 1) ^ F.card) /
        ((D : ℝ) ^ 4 + 1) ^ A.card := by
  rw [randomCoeff_second]
  simp [siteSize, SiteIndex, TNLean.PEPS.card_torusIncidentEdge]

theorem torus_L2 (A : Finset (TorusVertex L L)) :
    Real.sqrt (∫ x, randomCoeff A x ^ 2 ∂gaussianGraphLaw (torusGraph L L) D 1) ≤
      (D : ℝ)⁻¹ ^ halfPerimeter A := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [← pow_mul, Nat.mul_comm, twice_halfPerimeter]
  exact randomCoeff_boundary A

end PEPSProofs.AmplitudeFinitePowers
