import TNLean.PEPS.FundamentalTheorem.GaugeAction
import QICLean.Channel.PartialTrace

/-!
# Deterministic PEPS identities

The local Born weights from `eq:ZX` and the gauge-invariance premise of
`thm:invertiblegrouping` use TNLean's finite-graph PEPS, including its convention
for the inverse-transposed gauge at the opposite endpoint of each bond.
-/

open ManyBody (Edge)
open TNLean.PEPS
open scoped BigOperators ComplexConjugate Matrix

namespace PEPSProofs

/-- Expand a pairing of tensor-network coefficients and sum the prescribed
physical rows. The physical alphabet may vary by vertex. -/
theorem finite_double_layer_pairing {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    {P : V → Type*} (rows : ∀ v, Finset (P v)) (a b : (v : V) → P v → K → ℂ) :
    (∑ σ ∈ Fintype.piFinset rows,
      (∑ η : K, ∏ v, a v (σ v) η) * star (∑ η : K, ∏ v, b v (σ v) η)) =
      ∑ ket : K, ∑ bra : K, ∏ v, ∑ s ∈ rows v, a v s ket * star (b v s bra) := by
  classical
  simp only [Complex.star_def, map_sum, map_prod, Finset.sum_mul, Finset.mul_sum,
    ← Finset.prod_mul_distrib, Finset.prod_univ_sum]
  simp_rw [Finset.sum_comm (s := Fintype.piFinset rows)]
  rw [Finset.sum_comm]

/-- The diagonal pairing is the squared norm of the coefficient. -/
theorem finite_double_layer_summation {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    {P : V → Type*} (rows : ∀ v, Finset (P v)) (a : (v : V) → P v → K → ℂ) :
    (((∑ σ ∈ Fintype.piFinset rows, Complex.normSq (∑ η : K, ∏ v, a v (σ v) η)) : ℝ) : ℂ) =
      ∑ ket : K, ∑ bra : K, ∏ v, ∑ s ∈ rows v, a v s ket * star (a v s bra) := by
  simpa only [Complex.ofReal_sum, ← Complex.mul_conj, Complex.star_def] using
    (finite_double_layer_pairing rows a a)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

/-- Physical rows that survive a prescribed basis outcome at a vertex. -/
def outcomeRows (X : Finset V) (y : X → Fin p) (v : V) : Finset (Fin p) :=
  if h : v ∈ X then {y ⟨v, h⟩} else Finset.univ

/-- The unnormalized Born weight of a partial outcome, summed over its full completions. -/
noncomputable def bornWeight (A : Tensor G p) (X : Finset V) (y : X → Fin p) : ℝ :=
  ∑ σ ∈ Fintype.piFinset (outcomeRows X y), Complex.normSq (stateCoeff A σ)

/-- Per-site ket-bra entry at a partial outcome. Traced sites use `Eₓ = p Mₓ`. -/
noncomputable def outcomeEntry (A : Tensor G p) (X : Finset V) (y : X → Fin p)
    (v : V) (ket bra : VirtualConfig A) : ℂ :=
  ∑ s ∈ outcomeRows X y v,
    A.component v (fun e => ket e.1) s * star (A.component v (fun e => bra e.1) s)

/-- The paper's `eq:ZX` in the unnormalized `Eₓ` convention. -/
theorem bornWeight_eq_doubleLayer (A : Tensor G p) (X : Finset V) (y : X → Fin p) :
    (bornWeight A X y : ℂ) =
      ∑ ket : VirtualConfig A, ∑ bra : VirtualConfig A,
        ∏ v : V, outcomeEntry A X y v ket bra := by
  classical
  simpa only [bornWeight, outcomeEntry, stateCoeff] using
    (finite_double_layer_summation (K := VirtualConfig A) (outcomeRows X y)
      (fun v s η ↦ A.component v (fun e ↦ η e.1) s))

private def outcomeScale (p : ℕ) (X : Finset V) (v : V) : ℂ :=
  if v ∈ X then 1 else p

private theorem prod_outcomeScale (p : ℕ) (X : Finset V) :
    (∏ v : V, outcomeScale p X v) = (p : ℂ) ^ (Fintype.card V - X.card) := by
  classical
  calc
    _ = ∏ _v ∈ Xᶜ, (p : ℂ) := by
      rw [show Xᶜ = Finset.univ.filter (fun v => v ∉ X) by ext v; simp, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v ∈ X <;> simp [outcomeScale, hv]
    _ = _ := by rw [Finset.prod_const, Finset.card_compl]

/-- Equation `eq:ZX` with normalized traced sites, including the paper's
factor `p^(N - |X|)`. Measured rank-one sites carry no normalization. -/
theorem bornWeight_eq_normalizedDoubleLayer (A : Tensor G p) (hp : p ≠ 0)
    (X : Finset V) (y : X → Fin p) :
    (bornWeight A X y : ℂ) = (p : ℂ) ^ (Fintype.card V - X.card) *
      ∑ ket : VirtualConfig A, ∑ bra : VirtualConfig A,
        ∏ v : V, outcomeEntry A X y v ket bra / (if v ∈ X then 1 else (p : ℂ)) := by
  rw [bornWeight_eq_doubleLayer, ← prod_outcomeScale]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ket _ => Finset.sum_congr rfl fun bra _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hscale : outcomeScale p X v ≠ 0 := by
    by_cases hv : v ∈ X <;> simp [outcomeScale, hv, hp]
  change outcomeEntry A X y v ket bra =
    outcomeScale p X v * (outcomeEntry A X y v ket bra / outcomeScale p X v)
  rw [mul_comm, div_mul_cancel₀ _ hscale]

/-- Edge gauges preserve the unnormalized Born weight of every partial outcome.
The empty measured set gives invariance of `Z = ‖ψ‖²`, as in `thm:invertiblegrouping`. -/
theorem bornWeight_applyGauge (A : Tensor G p)
    (gauges : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (X : Finset V) (y : X → Fin p) :
    bornWeight (applyGauge A gauges) X y = bornWeight A X y := by
  unfold bornWeight
  simp only [applyGauge_stateCoeff]

/-- The conjugated partial trace in `lem:purification` pairs with the test matrix
in trace order. Here `Φ` is the already-contracted boundary state, `B` the
retained virtual legs and `E` the traced legs. The graph's outside-loop,
identity and Bell factors enter the paper's next step independently of `Φ`. -/
theorem cavity_boundary_trace_duality {B E : Type*} [Fintype B] [Fintype E]
    (Φ : B × E → ℂ) (O : Matrix B B ℂ) :
    (∑ i : B, ∑ j : B, (∑ e : E, Φ (i, e) * conj (Φ (j, e))) * O i j) =
      (((Matrix.partialTraceRight (Matrix.vecMulVec Φ (fun x => conj (Φ x)))).map conj) *
        O).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply, map_sum, map_mul,
    starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end PEPSProofs
