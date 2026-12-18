import PEPSProofs.ReadoutWickEightSixOrbitCheck

/-! Replay the concrete orbit sizes and representative checks inside Lean. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

section BatchChecks

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem orbitBatch0 : wickEightSixCheckBatch 0 = true := by decide +kernel

private theorem orbitBatch1 : wickEightSixCheckBatch 1 = true := by decide +kernel

private theorem orbitBatch2 : wickEightSixCheckBatch 2 = true := by decide +kernel

private theorem orbitBatch3 : wickEightSixCheckBatch 3 = true := by decide +kernel

private theorem orbitBatch4 : wickEightSixCheckBatch 4 = true := by decide +kernel

private theorem orbitBatch5 : wickEightSixCheckBatch 5 = true := by decide +kernel

private theorem orbitBatch6 : wickEightSixCheckBatch 6 = true := by decide +kernel

private theorem orbitBatch7 : wickEightSixCheckBatch 7 = true := by decide +kernel

private theorem orbitBatch8 : wickEightSixCheckBatch 8 = true := by decide +kernel

private theorem orbitBatch9 : wickEightSixCheckBatch 9 = true := by decide +kernel

private theorem orbitBatch10 : wickEightSixCheckBatch 10 = true := by decide +kernel

private theorem orbitBatch11 : wickEightSixCheckBatch 11 = true := by decide +kernel

private theorem orbitBatch12 : wickEightSixCheckBatch 12 = true := by decide +kernel

private theorem orbitBatch13 : wickEightSixCheckBatch 13 = true := by decide +kernel

private theorem orbitBatch14 : wickEightSixCheckBatch 14 = true := by decide +kernel

private theorem orbitBatch15 : wickEightSixCheckBatch 15 = true := by decide +kernel

private theorem orbitBatch16 : wickEightSixCheckBatch 16 = true := by decide +kernel

private theorem orbitBatch17 : wickEightSixCheckBatch 17 = true := by decide +kernel

private theorem orbitBatch18 : wickEightSixCheckBatch 18 = true := by decide +kernel

private theorem orbitBatch19 : wickEightSixCheckBatch 19 = true := by decide +kernel

private theorem orbitBatch20 : wickEightSixCheckBatch 20 = true := by decide +kernel

private theorem orbitBatch21 : wickEightSixCheckBatch 21 = true := by decide +kernel

private theorem orbitBatch22 : wickEightSixCheckBatch 22 = true := by decide +kernel

private theorem orbitBatch23 : wickEightSixCheckBatch 23 = true := by decide +kernel

private theorem orbitBatch24 : wickEightSixCheckBatch 24 = true := by decide +kernel

private theorem orbitBatch25 : wickEightSixCheckBatch 25 = true := by decide +kernel

private theorem orbitBatch26 : wickEightSixCheckBatch 26 = true := by decide +kernel

private theorem orbitBatch27 : wickEightSixCheckBatch 27 = true := by decide +kernel

private theorem orbitBatch28 : wickEightSixCheckBatch 28 = true := by decide +kernel

private theorem orbitBatch29 : wickEightSixCheckBatch 29 = true := by decide +kernel

private theorem orbitBatch30 : wickEightSixCheckBatch 30 = true := by decide +kernel

private theorem orbitBatch31 : wickEightSixCheckBatch 31 = true := by decide +kernel

private theorem orbitBatch32 : wickEightSixCheckBatch 32 = true := by decide +kernel

private theorem orbitBatch33 : wickEightSixCheckBatch 33 = true := by decide +kernel

private theorem orbitBatch34 : wickEightSixCheckBatch 34 = true := by decide +kernel

private theorem orbitBatch35 : wickEightSixCheckBatch 35 = true := by decide +kernel

private theorem orbitBatch36 : wickEightSixCheckBatch 36 = true := by decide +kernel

end BatchChecks

private theorem wickEightSixAllOrbitBatches (b : Fin 37) : wickEightSixCheckBatch b.val = true := by
  fin_cases b
  · exact orbitBatch0
  · exact orbitBatch1
  · exact orbitBatch2
  · exact orbitBatch3
  · exact orbitBatch4
  · exact orbitBatch5
  · exact orbitBatch6
  · exact orbitBatch7
  · exact orbitBatch8
  · exact orbitBatch9
  · exact orbitBatch10
  · exact orbitBatch11
  · exact orbitBatch12
  · exact orbitBatch13
  · exact orbitBatch14
  · exact orbitBatch15
  · exact orbitBatch16
  · exact orbitBatch17
  · exact orbitBatch18
  · exact orbitBatch19
  · exact orbitBatch20
  · exact orbitBatch21
  · exact orbitBatch22
  · exact orbitBatch23
  · exact orbitBatch24
  · exact orbitBatch25
  · exact orbitBatch26
  · exact orbitBatch27
  · exact orbitBatch28
  · exact orbitBatch29
  · exact orbitBatch30
  · exact orbitBatch31
  · exact orbitBatch32
  · exact orbitBatch33
  · exact orbitBatch34
  · exact orbitBatch35
  · exact orbitBatch36

theorem wickEightSixAllOrbitChecks (i : Fin wickEightSixData.size) : wickEightSixOrbitCheck i = true := by
  have hi : i.val < 148 := i.isLt
  exact wickEightSixCheck_of_batch i (wickEightSixAllOrbitBatches ⟨i.val / 4, by omega⟩)

private theorem wickEightSixRepresentativeCodes_ordered :
    (List.ofFn fun i : Fin wickEightSixData.size ↦ wickEightPermCode (wickEightSixRepresentative i)).IsChain
      (· < ·) := by decide +kernel

theorem wickEightSixRepresentativeCodes_injective :
    Function.Injective (fun i ↦ wickEightPermCode (wickEightSixRepresentative i)) := by
  intro i j h
  let codes := List.ofFn fun i : Fin wickEightSixData.size ↦ wickEightPermCode (wickEightSixRepresentative i)
  have hi : i.val < codes.length := by simpa only [codes, List.length_ofFn] using i.isLt
  have hj : j.val < codes.length := by simpa only [codes, List.length_ofFn] using j.isLt
  have hn : codes.Nodup := wickEightSixRepresentativeCodes_ordered.pairwise.imp (fun e ↦ ne_of_lt e)
  apply Fin.ext
  apply (hn.getElem_inj_iff (hi := hi) (hj := hj)).mp
  simpa only [codes, List.getElem_ofFn, Fin.eta] using h

theorem wickEightSixOrbitSize_sum : (∑ i, wickEightSixOrbitSize i) = 37577 := by decide +kernel

end PEPSProofs.ReadoutBorn
