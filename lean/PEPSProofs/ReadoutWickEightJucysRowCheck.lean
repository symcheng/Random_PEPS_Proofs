import PEPSProofs.ReadoutWickEightJucysCertificate
import PEPSProofs.ReadoutWickEightJucysFinalCheck
import PEPSProofs.ReadoutWickEightSixRowProof

/-! The checked seed and transitions make the final integer comparisons
apply to the original eight-copy rows. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 16000 in
theorem wickEightSixPackedRowCheck_of_jucys (table : ℕ → WickJucysPackedPairTable)
    (hfinal : table 8 = wickEightJucysStageTable7)
    (hbase : ∀ s : WickEightSpin,
      wickEightJucysPackedRead (table 1) (wickEightPermCode s) = wickEightJucysPackedSeed wickEightSixWeight s)
    (hstep : ∀ n, 0 < n → n ≤ 7 → ∀ b : Fin 64,
      wickEightJucysPackedCheckBatch (wickEightJucysPackedTransitionCheck (table n) (table (n + 1)) n) b.val = true)
    (i : WickEightSixOrbitIndex) : wickEightSixPackedRowCheck i = true := by
  let s := wickEightSixRepresentative i
  have hrows := wickEightJucysPackedRows_correct table wickEightSixWeight hbase hstep s
  have he : wickEightSixPackedRows i (List.finRange wickEightSixData.size) =
      wickEightJucysPackedRead wickEightJucysStageTable7 (wickEightPermCode s) := by
    rw [wickEightSixPackedRows_eq, wickEightSixOrbitRow_eq, wickEightSixOrbitRow_eq, ← hfinal]
    exact hrows.symm
  unfold wickEightSixPackedRowCheck
  rw [he]
  exact wickEightJucysFinalCheck_true i

end PEPSProofs.ReadoutBorn
