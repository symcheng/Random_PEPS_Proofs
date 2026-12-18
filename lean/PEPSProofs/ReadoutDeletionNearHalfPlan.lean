import PEPSProofs.ReadoutDeletionNearHalfCutDuality

/-! Finite sequences of adjacent-pair and singleton deletions combine as
conditional moments on the exact reserved core or leaf register. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Each block in the plan carries a conditional inverse moment under
its own Gaussian draw, with all other tensors fixed. -/
inductive ReadoutCutRatioPlan (q : ℝ) (h : V → Option (Fin 2)) (p : ℝ) : Finset V → Finset V → Type _
  | done (U : Finset V) : ReadoutCutRatioPlan q h p U ∅
  | delete {U C T : Finset V} (hCT : Disjoint C T) (K : ℝ≥0∞)
      (hK : ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) p K)
      (tail : ReadoutCutRatioPlan q h p (U \ C) T) :
      ReadoutCutRatioPlan q h p U (C ∪ T)

def ReadoutCutRatioPlan.cost {q : ℝ} {h : V → Option (Fin 2)} {p : ℝ} {U C : Finset V}
    (plan : ReadoutCutRatioPlan (G := G) (D := D) q h p U C) : ℝ≥0∞ :=
  match plan with
  | .done _ => 1
  | .delete _ K _ tail => K * tail.cost

/-- The conditional moment bounds stated in the manuscript can be
multiplied along the deletion sequence even in the presence of an
exterior-dependent history weight. -/
theorem readoutCutRatioPlan_weighted_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) {p : ℝ} (hp : 0 ≤ p) {U C : Finset V}
    (plan : ReadoutCutRatioPlan (G := G) (D := D) q h p U C)
    (g : gaussianGraphSamples G D 2 → ℝ≥0∞) (hg : Measurable g) (hExt : deletionExteriorWeight D C g) :
    (∫⁻ x, g x * deletionForwardRatio q h U (U \ C) x ^ p ∂gaussianGraphLaw G D 2) ≤
      plan.cost * ∫⁻ x, g x ∂gaussianGraphLaw G D 2 := by
  induction plan with
  | done U =>
    have heq :
        (fun x ↦ g x * deletionForwardRatio q h U (U \ ∅) x ^ p) =ᵐ[gaussianGraphLaw G D 2] g := by
      filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD] with x hx
      have hNe : deletionContraction q h U x ≠ 0 := (hx h U).ne'
      simp only [Finset.sdiff_empty, deletionForwardRatio, div_self hNe, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
    rw [lintegral_congr_ae heq, ReadoutCutRatioPlan.cost, one_mul]
  | @delete U C T hCT K hK tail ih =>
    let M := U \ C
    let F := M \ T
    have hE : U \ (C ∪ T) = F := by
      ext x
      simp only [F, M, Finset.mem_sdiff, Finset.mem_union, not_or]
      exact and_assoc.symm
    let a := deletionForwardRatio (G := G) (D := D) q h U M
    let b := deletionForwardRatio (G := G) (D := D) q h M F
    let W x := g x * b x ^ p
    have ha : Measurable a := deletionForwardRatio_measurable q h U M
    have hb : Measurable b := deletionForwardRatio_measurable q h M F
    have hW : Measurable W := hg.mul (hb.pow_const _)
    have hBg := deletionForwardRatio_outside (G := G) (D := D) q h M F C Finset.sdiff_disjoint
      (Finset.sdiff_disjoint.mono_left Finset.sdiff_subset)
    have hCE : deletionExteriorWeight D C g := deletionExteriorWeight_mono Finset.subset_union_left hExt
    have hTE : deletionExteriorWeight D T g := deletionExteriorWeight_mono Finset.subset_union_right hExt
    have hWC : deletionExteriorWeight D C W := by
      intro x y hxy
      exact congrArg₂ (· * ·) (hCE x y hxy) (congrArg (· ^ p) (hBg x y hxy))
    have hlocal := readoutCut_weighted_bound C (fun x ↦ a x ^ p) W (ha.pow_const _) hW hWC K hK
    have hassoc :
        (fun x ↦ g x * deletionForwardRatio q h U (U \ (C ∪ T)) x ^ p) =ᵐ[gaussianGraphLaw G D 2]
          (fun x ↦ W x * a x ^ p) := by
      filter_upwards [deletionForwardRatio_mul_ae (G := G) hq hq₁ hD h U M F] with x hx
      rw [hE, hx, ENNReal.mul_rpow_of_nonneg _ _ hp]
      change g x * (a x ^ p * b x ^ p) = W x * a x ^ p
      unfold W
      ac_rfl
    rw [lintegral_congr_ae hassoc, ReadoutCutRatioPlan.cost, mul_assoc]
    exact hlocal.trans (mul_le_mul_of_nonneg_left (ih hTE) zero_le)

/-- A prescribed sequence of blocks supplies the single conditional
cut estimate required by the core/leaf Hölder argument. -/
theorem readoutCutRatioPlan_moment {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) {p : ℝ} (hp : 0 ≤ p) {U C : Finset V}
    (plan : ReadoutCutRatioPlan (G := G) (D := D) q h p U C) :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) p plan.cost :=
  readoutCut_bound_of_all_exterior_weights C (fun x ↦ deletionForwardRatio q h U (U \ C) x ^ p)
    ((deletionForwardRatio_measurable q h U (U \ C)).pow_const _) _
    (readoutCutRatioPlan_weighted_bound hq hq₁ hD h hp plan)

end PEPSProofs.ReadoutBorn
