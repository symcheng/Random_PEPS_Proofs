import PEPSProofs.CheckerboardSevenPolygonRoots

/-! Full directional endpoint calculation. Build separately on the compute server.
All 32 distinct roots share a single recurrence graph, including (55, 0). -/

namespace PEPSProofs.ReadoutBorn

open Lean Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false in
run_cmd do
  liftTermElabM <| certifyClosingRoots `PEPSProofs.ReadoutBorn.ClosingBatch closingRootList

/- These tables collect kernel definitions without executable code. The
batch proof reduces them in the kernel. The two uses of the eastward
55-step root share exactly the same definition. -/

noncomputable def closingCenterValues : List ℕ :=
  [ClosingBatch.packedRoot_19_0, ClosingBatch.packedRoot_21_0, ClosingBatch.packedRoot_23_0, ClosingBatch.packedRoot_25_0,
   ClosingBatch.packedRoot_27_0, ClosingBatch.packedRoot_29_0, ClosingBatch.packedRoot_31_0, ClosingBatch.packedRoot_33_0,
   ClosingBatch.packedRoot_35_0, ClosingBatch.packedRoot_37_0, ClosingBatch.packedRoot_39_0, ClosingBatch.packedRoot_41_0,
   ClosingBatch.packedRoot_43_0, ClosingBatch.packedRoot_45_0, ClosingBatch.packedRoot_47_0, ClosingBatch.packedRoot_49_0,
   ClosingBatch.packedRoot_51_0, ClosingBatch.packedRoot_53_0, ClosingBatch.packedRoot_55_0, ClosingBatch.packedRoot_57_0,
   ClosingBatch.packedRoot_59_0, ClosingBatch.packedRoot_61_0, ClosingBatch.packedRoot_63_0, ClosingBatch.packedRoot_65_0,
   ClosingBatch.packedRoot_67_0, ClosingBatch.packedRoot_69_0, ClosingBatch.packedRoot_71_0, ClosingBatch.packedRoot_73_0,
   ClosingBatch.packedRoot_75_0]

noncomputable def closingStripValues : List ℕ :=
  [ClosingBatch.packedRoot_55_0, ClosingBatch.packedRoot_55_1, ClosingBatch.packedRoot_55_2, ClosingBatch.packedRoot_55_3]

theorem closingBatch_verified : closingBatchCheck closingCenterValues closingStripValues = true := by
  decide +kernel

theorem closingCenters_verified : closingCentersChecked := by
  apply closingCenters_of_table closingBatch_verified
  intro i hi
  interval_cases i
  · exact ClosingBatch.packedRoot_eq_19_0
  · exact ClosingBatch.packedRoot_eq_21_0
  · exact ClosingBatch.packedRoot_eq_23_0
  · exact ClosingBatch.packedRoot_eq_25_0
  · exact ClosingBatch.packedRoot_eq_27_0
  · exact ClosingBatch.packedRoot_eq_29_0
  · exact ClosingBatch.packedRoot_eq_31_0
  · exact ClosingBatch.packedRoot_eq_33_0
  · exact ClosingBatch.packedRoot_eq_35_0
  · exact ClosingBatch.packedRoot_eq_37_0
  · exact ClosingBatch.packedRoot_eq_39_0
  · exact ClosingBatch.packedRoot_eq_41_0
  · exact ClosingBatch.packedRoot_eq_43_0
  · exact ClosingBatch.packedRoot_eq_45_0
  · exact ClosingBatch.packedRoot_eq_47_0
  · exact ClosingBatch.packedRoot_eq_49_0
  · exact ClosingBatch.packedRoot_eq_51_0
  · exact ClosingBatch.packedRoot_eq_53_0
  · exact ClosingBatch.packedRoot_eq_55_0
  · exact ClosingBatch.packedRoot_eq_57_0
  · exact ClosingBatch.packedRoot_eq_59_0
  · exact ClosingBatch.packedRoot_eq_61_0
  · exact ClosingBatch.packedRoot_eq_63_0
  · exact ClosingBatch.packedRoot_eq_65_0
  · exact ClosingBatch.packedRoot_eq_67_0
  · exact ClosingBatch.packedRoot_eq_69_0
  · exact ClosingBatch.packedRoot_eq_71_0
  · exact ClosingBatch.packedRoot_eq_73_0
  · exact ClosingBatch.packedRoot_eq_75_0

theorem closingStrips_verified : ∀ h, closingStripChecked (closingRoot 55 h) = true := by
  apply closingStrips_of_table closingBatch_verified
  intro h
  fin_cases h
  · exact ClosingBatch.packedRoot_eq_55_0
  · exact ClosingBatch.packedRoot_eq_55_1
  · exact ClosingBatch.packedRoot_eq_55_2
  · exact ClosingBatch.packedRoot_eq_55_3

theorem polygonSeries_seven :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  exact polygonSeries_of_closingDigits closingCenters_verified closingStrips_verified

end PEPSProofs.ReadoutBorn
