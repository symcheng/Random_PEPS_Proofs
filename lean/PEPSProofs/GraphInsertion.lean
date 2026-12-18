import TNLean.PEPS.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin

/-! Finite-graph single-hole contraction for `def:cavity`. The two virtual
assignments share their labels across each edge, using TNLean's incidence type. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

namespace PEPSProofs

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ}

/-- Virtual multi-indices on the half-edges of one site. -/
abbrev SiteIndex (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) :=
  IncidentEdge G v → Fin D

abbrev SiteOperators (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :=
  (v : V) → Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ

/-- Restrict one global bond configuration to the edges incident to `v`. -/
abbrev atSite (v : V) (config : Edge G → Fin D) : SiteIndex G D v :=
  fun e ↦ config e.1

/-- The unnormalized contraction in the paper's double-layer convention. -/
noncomputable def doubleContraction (M : SiteOperators G D) : ℂ :=
  ∑ ket : Edge G → Fin D, ∑ bra : Edge G → Fin D,
    ∏ v : V, M v (atSite v ket) (atSite v bra)

/-- The unnormalized environment, with transposed external indices so its
pairing with the inserted matrix is a trace. -/
noncomputable def cavityKernel (M : SiteOperators G D) (v : V) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  open scoped Classical in
  fun i j ↦ ∑ ket : Edge G → Fin D, ∑ bra : Edge G → Fin D,
    if atSite v bra = i ∧ atSite v ket = j then
      ∏ w ∈ Finset.univ.erase v, M w (atSite w ket) (atSite w bra)
    else 0

/-- The finite environment depends only on operators at other sites. -/
theorem cavityKernel_congr_off_root {M N : SiteOperators G D} (v : V)
    (h : ∀ w, w ≠ v → M w = N w) : cavityKernel M v = cavityKernel N v := by
  ext i j
  unfold cavityKernel
  refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
  apply ite_congr rfl
  · intro _
    exact Finset.prod_congr rfl fun w hw ↦ by rw [h w (Finset.ne_of_mem_erase hw)]
  · intro _; rfl

theorem doubleContraction_update_eq_trace (M : SiteOperators G D) (v : V)
    (O : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    doubleContraction (Function.update M v O) = (cavityKernel M v * O).trace := by
  classical
  let f (ket bra : Edge G → Fin D) := ∏ w ∈ Finset.univ.erase v, M w (atSite w ket) (atSite w bra)
  let g (i j : SiteIndex G D v) (ket bra : Edge G → Fin D) :=
    (if atSite v bra = i ∧ atSite v ket = j then f ket bra else 0) * O j i
  calc
    _ = ∑ ket : Edge G → Fin D, ∑ bra : Edge G → Fin D,
          f ket bra * O (atSite v ket) (atSite v bra) := by
      unfold doubleContraction
      refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun w hw ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    _ = ∑ ket : Edge G → Fin D, ∑ bra : Edge G → Fin D, ∑ i, ∑ j, g i j ket bra := by
      refine Finset.sum_congr rfl fun ket _ ↦ Finset.sum_congr rfl fun bra _ ↦ ?_
      simp only [g, ite_mul, zero_mul]
      rw [Finset.sum_eq_single (atSite v bra)]
      · rw [Finset.sum_eq_single (atSite v ket)]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    _ = ∑ i, ∑ j, ∑ ket : Edge G → Fin D, ∑ bra : Edge G → Fin D, g i j ket bra := by
      let VPair := (Edge G → Fin D) × (Edge G → Fin D)
      let LPair := SiteIndex G D v × SiteIndex G D v
      have comm : (∑ a : VPair, ∑ b : LPair, g b.1 b.2 a.1 a.2) =
          ∑ b : LPair, ∑ a : VPair, g b.1 b.2 a.1 a.2 := Finset.sum_comm
      simpa only [VPair, LPair, Fintype.sum_prod_type] using comm
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cavityKernel, f,
        g, Finset.sum_mul]

/-- Trace-one cavity on the nonzero-normalizer event. -/
noncomputable def cavityState (M : SiteOperators G D) (v : V) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  (cavityKernel M v).trace⁻¹ • cavityKernel M v

theorem cavityState_trace (M : SiteOperators G D) (v : V)
    (h : (cavityKernel M v).trace ≠ 0) : (cavityState M v).trace = 1 := by
  simp [cavityState, Matrix.trace_smul, inv_mul_cancel₀ h]

/-- Tracing the root means inserting the identity on the separate virtual legs.
The normalization factor for a graph cancels in this ratio. -/
theorem insertion_ratio_eq_trace (M : SiteOperators G D) (v : V)
    (O : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    doubleContraction (Function.update M v O) / doubleContraction (Function.update M v 1) =
      (cavityState M v * O).trace := by
  rw [doubleContraction_update_eq_trace, doubleContraction_update_eq_trace, Matrix.mul_one,
    cavityState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

end PEPSProofs
