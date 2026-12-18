import PEPSProofs.ReadoutWickEightJucysBaseBasic
import PEPSProofs.ReadoutWickEightJucysBaseData

/-! Kernel certificates for the allowed-orbit seed entries. -/

namespace PEPSProofs.ReadoutBorn

section Checks

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem baseBatch00 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 0 = true := by
  decide +kernel

private theorem baseBatch01 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 1 = true := by
  decide +kernel

private theorem baseBatch02 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 2 = true := by
  decide +kernel

private theorem baseBatch03 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 3 = true := by
  decide +kernel

private theorem baseBatch04 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 4 = true := by
  decide +kernel

private theorem baseBatch05 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 5 = true := by
  decide +kernel

private theorem baseBatch06 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 6 = true := by
  decide +kernel

private theorem baseBatch07 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 7 = true := by
  decide +kernel

private theorem baseBatch08 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 8 = true := by
  decide +kernel

private theorem baseBatch09 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 9 = true := by
  decide +kernel

private theorem baseBatch10 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 10 = true := by
  decide +kernel

private theorem baseBatch11 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 11 = true := by
  decide +kernel

private theorem baseBatch12 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 12 = true := by
  decide +kernel

private theorem baseBatch13 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 13 = true := by
  decide +kernel

private theorem baseBatch14 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 14 = true := by
  decide +kernel

private theorem baseBatch15 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 15 = true := by
  decide +kernel

private theorem baseBatch16 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 16 = true := by
  decide +kernel

private theorem baseBatch17 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 17 = true := by
  decide +kernel

private theorem baseBatch18 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 18 = true := by
  decide +kernel

private theorem baseBatch19 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 19 = true := by
  decide +kernel

private theorem baseBatch20 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 20 = true := by
  decide +kernel

private theorem baseBatch21 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 21 = true := by
  decide +kernel

private theorem baseBatch22 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 22 = true := by
  decide +kernel

private theorem baseBatch23 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 23 = true := by
  decide +kernel

private theorem baseBatch24 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 24 = true := by
  decide +kernel

private theorem baseBatch25 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 25 = true := by
  decide +kernel

private theorem baseBatch26 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 26 = true := by
  decide +kernel

private theorem baseBatch27 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 27 = true := by
  decide +kernel

private theorem baseBatch28 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 28 = true := by
  decide +kernel

private theorem baseBatch29 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 29 = true := by
  decide +kernel

private theorem baseBatch30 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 30 = true := by
  decide +kernel

private theorem baseBatch31 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 31 = true := by
  decide +kernel

private theorem baseBatch32 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 32 = true := by
  decide +kernel

private theorem baseBatch33 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 33 = true := by
  decide +kernel

private theorem baseBatch34 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 34 = true := by
  decide +kernel

private theorem baseBatch35 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 35 = true := by
  decide +kernel

private theorem baseBatch36 : wickEightJucysBaseOrbitBatch wickEightJucysBaseTable 36 = true := by
  decide +kernel

end Checks

/-- Every allowed orbit has the correct seed values at all cached members. -/
theorem wickEightJucysBaseAllOrbits (i : WickEightSixOrbitIndex) :
    wickEightJucysBaseOrbitCheck wickEightJucysBaseTable i = true := by
  apply wickEightJucysBaseOrbitCheck_of_batches
  intro b
  fin_cases b
  · exact baseBatch00
  · exact baseBatch01
  · exact baseBatch02
  · exact baseBatch03
  · exact baseBatch04
  · exact baseBatch05
  · exact baseBatch06
  · exact baseBatch07
  · exact baseBatch08
  · exact baseBatch09
  · exact baseBatch10
  · exact baseBatch11
  · exact baseBatch12
  · exact baseBatch13
  · exact baseBatch14
  · exact baseBatch15
  · exact baseBatch16
  · exact baseBatch17
  · exact baseBatch18
  · exact baseBatch19
  · exact baseBatch20
  · exact baseBatch21
  · exact baseBatch22
  · exact baseBatch23
  · exact baseBatch24
  · exact baseBatch25
  · exact baseBatch26
  · exact baseBatch27
  · exact baseBatch28
  · exact baseBatch29
  · exact baseBatch30
  · exact baseBatch31
  · exact baseBatch32
  · exact baseBatch33
  · exact baseBatch34
  · exact baseBatch35
  · exact baseBatch36

end PEPSProofs.ReadoutBorn
