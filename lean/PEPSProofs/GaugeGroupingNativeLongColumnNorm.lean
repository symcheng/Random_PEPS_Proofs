import PEPSProofs.GaugeGroupingNativeLongColumn
import PEPSProofs.GaugeGroupingNormalColumnContraction

/-! The actual reference transfer on each ordinary column has operator norm at most one. -/

open TNLean.PEPS ManyBody
open scoped Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- The column bound used in the perturbation estimate holds on actual physical and
virtual coordinates, for every column along the growing native corridor. -/
theorem norm_nativeGaugeRectangleReference_longColumn_le_one {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 2 ≤ p) :
    let s := Nat.clog p d
    ∀ (hx : a + nativeGaugeReferenceWidth s l c r ≤ L) (hy : b + (4*s+7) ≤ L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (x : Fin (nativeGaugeReferenceWidth s l c r)),
    2*s+6*l ≤ x.val → x.val < 2*s+6*l+(c+1) →
    let F := rectangleWireGridSiteEquiv hx hy
    ‖gaugeColumnMatrix (k := 4*s+6)
      (fun y q σ ↦ nativeGaugeRectangleReference hL (by omega) s hx hy left right (F (x,y)).val
        (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) σ) (fun _ ↦ 1)‖ ≤ 1 := by
  intro s hx hy left right x hleft hright F
  have h : (fun (y : Fin (4*s+7)) q σ ↦ nativeGaugeRectangleReference hL (by omega) s hx hy left right
      (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) σ) =
      longColumnSiteTensor (by omega) s x := by
    funext y q σ
    exact nativeGaugeRectangleReference_eq_longColumn hL (by omega) s hx hy left right x hleft hright y q σ
  rw [h]
  exact longColumnMatrix_opNorm_le_one hp x

end PEPSProofs.GaugeGrouping
