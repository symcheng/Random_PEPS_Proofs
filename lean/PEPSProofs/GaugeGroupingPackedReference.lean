import PEPSProofs.GaugeGroupingReferenceLocalCertificate
import PEPSProofs.GaugeGroupingCorridor

/-! Lift the actual per-rectangle comparison to every rectangle of the Gaussian packing. -/

open TNLean.PEPS ManyBody Matrix QICLean.ComplexGaussian
open scoped BigOperators Matrix MatrixOrder

namespace PEPSProofs.GaugeGrouping

variable {p d L : ℕ} [NeZero p] [NeZero d] [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private theorem packedCoordinateFits (L n : ℕ) (j : Fin (L/n)) : n*j.val+n ≤ L := by
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left n j.isLt).trans (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self L n)

/-- The reference tensor entries in the same indexed Gaussian chart as the packed good event. -/
noncomputable def GaugeReferenceCircuit.packedReference (g : GaugeReferenceCircuit p d)
    (hp : 2 ≤ p) (hL : 8 ≤ L) (B : ℕ)
    (j : RectangleIndex L g.height (g.width B)) (i : RectangleSite g.height (g.width B) × TorusEntry p d) : ℂ :=
  let v := torusRectanglePacking L g.height (g.width B) (j,i.1)
  g.referenceTensor hL hp (packedCoordinateFits L (g.width B) j.1)
    (packedCoordinateFits L g.height j.2) v ((nativeTorusSiteIndexEquiv v).symm i.2.2) i.2.1

/-- Every reference entry is bounded by one in the original Gaussian coordinates. -/
theorem GaugeReferenceCircuit.norm_packedReference_le_one (g : GaugeReferenceCircuit p d)
    (hp : 2 ≤ p) (hL : 8 ≤ L) (B : ℕ)
    (j : RectangleIndex L g.height (g.width B)) (i : RectangleSite g.height (g.width B) × TorusEntry p d) :
    ‖g.packedReference hp hL B j i‖ ≤ 1 := by
  unfold GaugeReferenceCircuit.packedReference GaugeReferenceCircuit.referenceTensor
  apply norm_nativeGaugeRectangleReference_le_one
  · exact norm_reversePhysicalGateWord_entry _ (norm_endpointPhysicalGateWord_entry
      (by omega : 0 < p) true g.left g.leftUnitary)
  · exact norm_endpointPhysicalGateWord_entry (by omega : 0 < p) false g.right g.rightUnitary

private theorem GaugeReferenceCircuit.goodEvent_native_bound (g : GaugeReferenceCircuit p d)
    (hp : 2 ≤ p) (hL : 8 ≤ L) {B : ℕ} (j : RectangleIndex L g.height (g.width B))
    (x : TorusGaugeSample L p d) (u : ℝ)
    (hgood : x ∈ torusRectangleGoodEvent L g.height (g.width B) p d (g.packedReference hp hL B) u j)
    (v : TorusVertex L L) (hv : v ∈ packedTorusRegion j)
    (q : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
    ‖torusGaugeTensor x v q σ -
      g.referenceTensor hL hp (packedCoordinateFits L (g.width B) j.1)
        (packedCoordinateFits L g.height j.2) v q σ‖ ≤ u := by
  obtain ⟨site,_,rfl⟩ := Finset.mem_map.mp hv
  let v := torusRectanglePacking L g.height (g.width B) (j,site)
  have hh := hgood (site,σ,nativeTorusSiteIndexEquiv v q)
  change ‖coordinate (v,σ,nativeTorusSiteIndexEquiv v q) x -
    g.referenceTensor hL hp (packedCoordinateFits L (g.width B) j.1)
      (packedCoordinateFits L g.height j.2) v
      ((nativeTorusSiteIndexEquiv v).symm (nativeTorusSiteIndexEquiv v q)) σ‖ ≤ u at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh

set_option maxHeartbeats 1500000 in
/-- All good rectangles supply the native local comparison simultaneously for every
input-adaptive admissible partition and every invertible virtual gauge. -/
theorem GaugeReferenceCircuit.torusGaugeRectanglesValid (Labels : Type*) (g : GaugeReferenceCircuit p d)
    (hp : 2 ≤ p) (hd : 2 ≤ d) (hL : 8 ≤ L) (B : ℕ)
    (hfit : g.height < L) (wfit : g.width B < L) (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    let s := Nat.clog p d
    let l := endpointWordLength p d g.leftLen
    let r := endpointWordLength p d g.rightLen
    let C := gaugeColumnPerturbationConstant p d (4*s+6)
    let w := g.width B
    Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) *
        (w*(C*u)*(2*C)^(4*s+6*l+6*r)*(1+C*u)^w) ≤ g.γ^2/4 →
    TorusGaugeRectanglesValid (L := L) Labels B (g.packedReference hp hL B) u := by
  classical
  intro s l r C w hsmall x block hblock G j hgood
  have hfitX : g.corridorStart+B+1 ≤ g.width B := by
    unfold GaugeReferenceCircuit.corridorStart GaugeReferenceCircuit.width nativeGaugeReferenceWidth
    omega
  have hfitY : 2*s+7 ≤ g.height := by unfold GaugeReferenceCircuit.height; dsimp only [s]; omega
  obtain ⟨cut,bonds,hbonds,hinside,hcross⟩ :=
    exists_packedCorridor_crossings j hfitX hfitY block hblock
  refine ⟨bonds,hinside,hcross,?_⟩
  erw [packedTorusRegion_eq_coordinateRectangle]
  exact g.localCertificate hp hd hL (packedCoordinateFits L (g.width B) j.1)
    (packedCoordinateFits L g.height j.2) wfit hfit cut bonds hbonds G (torusGaugeTensor x) u hu hu₁ hsmall
    (fun v hv q σ ↦ g.goodEvent_native_bound hp hL j x u hgood v
      ((packedTorusRegion_eq_coordinateRectangle j).symm ▸ hv) q σ)

end PEPSProofs.GaugeGrouping
