import PEPSProofs.CheckerboardSevenPointRows
import PEPSProofs.CheckerboardSevenPointSpread

/-! Compute the full squared norm in native physical and incident coordinates. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

theorem rows_energy (L : K → B → Rim G {v} → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (ψ : Input B J) :
    energy (net {v} L s w U z) ψ =
      ‖s‖ ^ 2 * ∑ k, ∑ j, ∑ o, ‖∑ b, ψ (b,j) *
        physicalField (weightedRows (gaussianGraphRows z) w) U v (pointIndex v (L k b)) o‖ ^ 2 := by
  rw [energy_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (pointRows G D v).symm.sum_comp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp_rw [net_point, mul_left_comm (ψ _), ← Finset.mul_sum, norm_mul, mul_pow]

abbrev RowList (K : Type*) (q : Option (Fin 2)) := K × Fin (rowCount q)

def pointArray (L : K → B → Rim G {v} → Fin D) (q : Option (Fin 2))
    (z : gaussianGraphSamples G D 2) (r : RowList K q) (b : B) :=
  gaussianGraphRows z v (pickRow q r.2) (pointIndex v (L r.1 b))

theorem point_energy (L : K → B → Rim G {v} → Fin D)
    (s : ℂ) (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U)
    (z : gaussianGraphSamples G D 2) (ψ : Input B J) :
    energy (net {v} L s (effectWeight 0 h) U z) ψ =
      ‖s‖ ^ 2 * (energy (pointArray L (h v) z) ψ / (rowCount (h v) : ℝ)) := by
  rw [rows_energy, energy_eq, Fintype.sum_prod_type, Finset.sum_div]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (rowCount (h v))))), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ active_rows h U hv (gaussianGraphRows z)
    (fun b ↦ pointIndex v (L k b)) (fun b ↦ ψ (b,j))

theorem scale_sq (D n : ℕ) : ‖scaleAt D n‖ ^ 2 = ((D : ℝ) ^ n)⁻¹ := by
  rw [scaleAt, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (by positivity)]

theorem normalized_point (L : K → B → Rim G {v} → Fin D)
    (n : ℕ) (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U)
    (z : gaussianGraphSamples G D 2) (ψ : Input B J) :
    energy (net {v} L (scaleAt D n) (effectWeight 0 h) U z) ψ =
      energy (pointArray L (h v) z) ψ / ((rowCount (h v) : ℝ) * D ^ n) := by
  rw [point_energy _ _ _ _ hv, scale_sq, div_mul_eq_div_div, div_eq_inv_mul _ ((D : ℝ) ^ n)]

theorem point_dim (q : Option (Fin 2)) {n : ℕ} (hc : Fintype.card K = D ^ n) :
    Fintype.card (RowList K q) = rowCount q * D ^ n := by
  simp only [RowList, Fintype.card_prod, Fintype.card_fin, hc, mul_comm _ (rowCount q)]

end PEPSProofs.ReadoutBorn.SevenBoundary
