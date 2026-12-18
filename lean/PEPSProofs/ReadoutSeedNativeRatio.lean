import PEPSProofs.ReadoutSeedCutMatrix

/-! The three-site insertion ratio uses the unit exterior purification and
one factor of the bond dimension per internal seed edge. -/

open ManyBody (Edge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

theorem seedCut_nativeRatio (A : SiteRows G D p) (U S : Finset V) (hD : 0 < D)
    (h : 0 < ((seedCut (G := G) S).cutGram A U).trace.re) :
    partialContraction A U / partialContraction A (U \ S) =
      (∑ σ : (v : V) → Fin p ⊕ SiteIndex G D v, Complex.normSq
        (∑ b : (seedCut (G := G) S).BoundaryEdge → Fin D,
          (seedCut (G := G) Sᶜ).cutAmplitude A U (fun v ↦ σ v.val) (b ∘ (seedBoundaryEquiv S).symm) *
            seedExteriorUnit (seedCut (G := G) S) A U (b, fun v ↦ σ v.val))) /
        (D : ℝ) ^ Fintype.card (seedCut (G := G) Sᶜ).InternalEdge := by
  let c := seedCut (G := G) S
  have hA : c.cutAmplitude A (U \ S) = c.cutAmplitude A U := by
    apply c.cutAmplitude_congr (fun _ ↦ rfl)
    intro v
    have hv : v.val ∉ S := v.property
    simp [Finset.mem_sdiff, hv]
  have hG : c.cutGram A (U \ S) = c.cutGram A U := by simp only [cutGram, hA]
  rw [seedCut_partialContraction_unitBoundary A U S h,
    seedCut_partialContraction_inactive A (U \ S) S Finset.sdiff_disjoint, hG]
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp
  simp [c, h.ne']

end PEPSProofs.ReadoutBorn
