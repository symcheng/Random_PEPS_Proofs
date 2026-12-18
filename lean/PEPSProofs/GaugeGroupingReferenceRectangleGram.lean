import PEPSProofs.GaugeGroupingNormalizedLocalGram
import PEPSProofs.GaugeGroupingReferenceColumnPerturbation
import PEPSProofs.GaugeGroupingRadius

/-! Combine the actual reference-column estimate with normalized record rescaling. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The fixed-geometry reference radius works uniformly for every corridor width. -/
theorem exists_nativeGaugeReferenceRadius (p d l r : ℕ) (δ : ℝ) (hd : 0 < d) (hδ : 0 < δ) :
    let s := Nat.clog p d
    let C := gaugeColumnPerturbationConstant p d (4*s+6)
    ∃ ρ > (0 : ℝ), ∀ w : ℕ, 0 < w → ρ/w ≤ 1 ∧
      Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) *
        (w*(C*(ρ/w))*(2*C)^(4*s+6*l+6*r)*(1+C*(ρ/w))^w) ≤ δ/4 := by
  intro s C
  have hC : 1 ≤ C := le_max_left _ _
  have hH : 0 < Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) := by
    have : Nonempty (Fin (4*s+7) → Fin d) := ⟨fun _ ↦ ⟨0,hd⟩⟩
    positivity
  obtain ⟨ρ,hρ,h⟩ := exists_uniform_rectangleRadius _ C (δ/4) (4*s+6*l+6*r) hH hC (by positivity)
  refine ⟨ρ,hρ,fun w hw ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := h w hw
  refine ⟨h₁,?_⟩
  convert h₂ using 1
  ring

/-- Given the exact endpoint reference gap, the native strip estimate gives the
recorded Gram comparison uniformly for all invertible gauges on horizontal cuts. -/
theorem nativeGaugeReference_recordedGram_of_gap {p d a b l c r k : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 2 ≤ p) :
    let s := Nat.clog p d
    let w := nativeGaugeReferenceWidth s l c r
    ∀ (hx : a+w ≤ L) (hy : b+(4*s+7) ≤ L) (hfit : 4*s+7 < L) (wfit : w < L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (_ : ∀ j σ i t, ‖(left j).2 σ i t‖ ≤ 1) (_ : ∀ j σ i t, ‖(right j).2 σ i t‖ ≤ 1)
    (A : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (bonds : Fin k ↪ Edge (torusGraph L L)) (_ : ∀ j, ∃ v, bonds j = torusRightEdge v)
    (G : Edge (torusGraph L L) → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z₀ : Fin k → Fin d)
    (u δ : ℝ) (_ : 0 ≤ u) (_ : u ≤ 1) (_ : 0 ≤ δ),
    let R : Finset (TorusVertex L L) := torusContiguousRectangle a b w (4*s+7)
    let A₀ := nativeGaugeRectangleReference hL (by omega) s hx hy left right
    let C := gaugeColumnPerturbationConstant p d (4*s+6)
    Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) *
        (w*(C*u)*(2*C)^(4*s+6*l+6*r)*(1+C*u)^w) ≤ δ/4 →
    (∀ v ∈ R, ∀ q σ, ‖A v q σ - A₀ v q σ‖ ≤ u) →
    (regionalPhysicalMatrix R (fun _ ↦ 1) A₀ = 0) →
    (∀ x, δ*‖x‖ ≤ ‖(regionalPhysicalMatrix R (normalizedWireRecords bonds G z₀) A₀).toEuclideanLin x‖) →
    (2 : ℂ) • ((regionalPhysicalMatrix R (fun _ ↦ 1) A)ᴴ * regionalPhysicalMatrix R (fun _ ↦ 1) A) ≤
      ∑ z, (regionalPhysicalMatrix R (wireRecordProjectors bonds G z) A)ᴴ *
        regionalPhysicalMatrix R (wireRecordProjectors bonds G z) A := by
  intro s w hx hy hfit wfit left right hleft hright A bonds hbonds G z₀ u δ hu hu₁ hδ R A₀ C hsmall hA hzero hmin
  have hnorm (e : Edge (torusGraph L L)) : ‖normalizedWireRecords bonds G z₀ e‖ ≤ 1 :=
    (norm_normalizedWireRecords bonds G z₀ e).le
  have hvis (v : TorusVertex L L) : normalizedWireRecords bonds G z₀ (torusUpEdge v) = 1 := by
    apply normalizedWireRecords_eq_one_of_off_cut
    rintro ⟨j,hj⟩
    obtain ⟨q,hq⟩ := hbonds j
    exact torusRightEdge_ne_torusUpEdge q v (hq.symm.trans hj)
  have hcoh := nativeGaugeRectangle_columnPerturbation hL hp hx hy hfit wfit left right hleft hright A
    (fun _ ↦ 1) (fun _ ↦ norm_one.le) (fun _ ↦ rfl) u hu hu₁ hA
  have hrec := nativeGaugeRectangle_columnPerturbation hL hp hx hy hfit wfit left right hleft hright A
    (normalizedWireRecords bonds G z₀) hnorm hvis u hu hu₁ hA
  exact regionalPhysicalMatrix_recordedGram_of_reference R bonds G z₀ A A₀ hδ hzero
    (hcoh.trans hsmall) (hrec.trans hsmall) hmin

end PEPSProofs.GaugeGrouping
