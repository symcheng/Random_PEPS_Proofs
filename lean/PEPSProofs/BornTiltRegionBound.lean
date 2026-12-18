import PEPSProofs.BornTiltActualStep
import PEPSProofs.BornTiltScheduledPlan

/-! Apply the concrete same-sample Gamma moments at every scheduled
deletion. The exterior Born density integrates to one. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.BornDeletionOrder

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}
variable {W : Finset V} {root : W} (O : BornDeletionOrder G W root)

/-- The local Gamma coefficient at a position of the deletion schedule. -/
def gammaCost (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X : Finset V)
    (q l : ℝ) (α β γ : Fin W.card → ℝ) (i : Fin W.card) : ℝ≥0∞ :=
  let v := (O.enumerate i).val
  let d := D ^ (O.selectedLegs i).card
  if v ∈ X then
    bornTiltThreeFactorCost d (bornSiteProfile K a v) (bornSiteProfile H y v) q l (α i) (β i) (γ i)
  else bornTiltTwoFactorCost d (bornSiteProfile H y v) l (β i) (γ i)

/-- Integrate the full target quotient and the tilt quotient along the
breadth-first order, using closed-leg Gamma shapes at each actual step. -/
theorem weightedDeletion_lintegral_le_gamma (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X : Finset V) {q l : ℝ}
    (hq : 0 ≤ q) (hl : 0 ≤ l) (α β γ : Fin W.card → ℝ)
    (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) (hlβ : ∀ i, 1 ≤ l * β i)
    (hγshape : ∀ i, l * γ i < ((p * D ^ (O.selectedLegs i).card : ℕ) : ℝ))
    (hTarget : ∀ i, (O.enumerate i).val ∈ X →
      0 < α i ∧ (α i)⁻¹ + (β i)⁻¹ + (γ i)⁻¹ = 1 ∧
      q * α i < (bornClosedSiteShape (D ^ (O.selectedLegs i).card)
        (bornSiteProfile K a (O.enumerate i).val) : ℝ))
    (hSkip : ∀ i, (O.enumerate i).val ∉ X → (β i)⁻¹ + (γ i)⁻¹ = 1) :
    (∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ W) y) *
      bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) q l z ∂gaussianGraphLaw G D p) ≤
      ∏ i, O.gammaCost (D := D) H K y a X q l α β γ i := by
  let E (z : gaussianGraphSamples G D p) :=
    ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ W) y)
  have hLoc := gaussianGraph_bornTilt_localize (G := G) (D := D) hD hp H W y
    (fun j ↦ if j = 0 then Finset.univ \ W else Finset.univ) 1 (by simp) (by simp)
  have hE : Measurable E := (measurable_gaussianGraph_bornTiltWeight H _ y).ennreal_ofReal
  have hEx (z z' : gaussianGraphSamples G D p) (h : ∀ v ∉ W, z v = z' v) : E z = E z' :=
    congrArg ENNReal.ofReal (hLoc.2.2.1 z z' h)
  have hMass : (∫⁻ z, E z ∂gaussianGraphLaw G D p) = 1 :=
    gaussianGraph_bornTiltWeight_lintegral hD hp H (Finset.univ \ W) y
  have h := O.scheduledPlan_weighted_bound hD hp H K y a X q l
    (O.gammaCost (D := D) H K y a X q l α β γ) ?_ E hE hEx
  · simpa only [E, hMass, mul_one] using h
  · intro i
    dsimp only
    let v := (O.enumerate i).val
    let U := O.remaining Finset.univ (i.val + 1)
    have hv : v ∉ U := by
      change v ∉ O.remaining Finset.univ (i.val + 1)
      rw [O.remaining_succ]
      exact Finset.notMem_erase _ _
    rw [← O.insert_postdelete i]
    by_cases hvX : v ∈ X
    · obtain ⟨ha, hconj, haShape⟩ := hTarget i hvX
      simpa only [gammaCost, v, U, ite_eq_left hvX] using
        bornTiltDeletionStep_threeFactor_ae hD (zero_lt_one.trans hp).ne' H K y a X U v hv hvX
          (O.selectedLegs i) (O.selectedLegs_closed i) hq hl ha (hβ i) (hγ i) hconj (hlβ i) haShape (hγshape i)
    · simpa only [gammaCost, v, U, ite_eq_right hvX] using
        bornTiltDeletionStep_twoFactor_ae hD (zero_lt_one.trans hp).ne' H K y a X U v hv hvX
          (O.selectedLegs i) (O.selectedLegs_closed i) q hl (hβ i) (hγ i) (hSkip i hvX) (hlβ i) (hγshape i)

end PEPSProofs.ReadoutBorn.BornDeletionOrder
