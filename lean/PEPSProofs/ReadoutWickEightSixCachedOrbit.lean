import PEPSProofs.ReadoutWickEightSixCachedOrbitShard0
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard1
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard2
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard3
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard4
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard5
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard6
import PEPSProofs.ReadoutWickEightSixCachedOrbitShard7

/-! Certified cached packed members of every D=6 gauge orbit. -/

namespace PEPSProofs.ReadoutBorn

private theorem allCachedOrbitChecks (b : Fin 37) : wickEightSixCachedOrbitCheckBatch b.val = true := by
  fin_cases b
  · exact wickEightSixCachedOrbitBatch00
  · exact wickEightSixCachedOrbitBatch01
  · exact wickEightSixCachedOrbitBatch02
  · exact wickEightSixCachedOrbitBatch03
  · exact wickEightSixCachedOrbitBatch04
  · exact wickEightSixCachedOrbitBatch05
  · exact wickEightSixCachedOrbitBatch06
  · exact wickEightSixCachedOrbitBatch07
  · exact wickEightSixCachedOrbitBatch08
  · exact wickEightSixCachedOrbitBatch09
  · exact wickEightSixCachedOrbitBatch10
  · exact wickEightSixCachedOrbitBatch11
  · exact wickEightSixCachedOrbitBatch12
  · exact wickEightSixCachedOrbitBatch13
  · exact wickEightSixCachedOrbitBatch14
  · exact wickEightSixCachedOrbitBatch15
  · exact wickEightSixCachedOrbitBatch16
  · exact wickEightSixCachedOrbitBatch17
  · exact wickEightSixCachedOrbitBatch18
  · exact wickEightSixCachedOrbitBatch19
  · exact wickEightSixCachedOrbitBatch20
  · exact wickEightSixCachedOrbitBatch21
  · exact wickEightSixCachedOrbitBatch22
  · exact wickEightSixCachedOrbitBatch23
  · exact wickEightSixCachedOrbitBatch24
  · exact wickEightSixCachedOrbitBatch25
  · exact wickEightSixCachedOrbitBatch26
  · exact wickEightSixCachedOrbitBatch27
  · exact wickEightSixCachedOrbitBatch28
  · exact wickEightSixCachedOrbitBatch29
  · exact wickEightSixCachedOrbitBatch30
  · exact wickEightSixCachedOrbitBatch31
  · exact wickEightSixCachedOrbitBatch32
  · exact wickEightSixCachedOrbitBatch33
  · exact wickEightSixCachedOrbitBatch34
  · exact wickEightSixCachedOrbitBatch35
  · exact wickEightSixCachedOrbitBatch36

/-- The cache equals the exact deduplicated orbit list, with no reorder. -/
theorem wickEightSixCachedOrbit_eq (i : Fin wickEightSixData.size) :
    wickEightSixCachedOrbit i = (wickEightPackedOrbitCodes wickEightPackedRelabelingData
      (wickEightPermCode (wickEightSixRepresentative i))).dedup := by
  have hi : i.val < 148 := i.isLt
  exact wickEightSixCachedOrbit_eq_of_batch i (allCachedOrbitChecks ⟨i.val / 4, by omega⟩)

end PEPSProofs.ReadoutBorn
