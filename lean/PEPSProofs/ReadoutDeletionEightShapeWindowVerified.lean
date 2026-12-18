import PEPSProofs.ReadoutDeletionEightShapeLogVerified
import PEPSProofs.ReadoutDeletionEightShapeWindowCheck0
import PEPSProofs.ReadoutDeletionEightShapeWindowCheck1
import PEPSProofs.ReadoutDeletionEightShapeWindowCheck2
import PEPSProofs.ReadoutDeletionEightShapeWindowCheck3
import PEPSProofs.ReadoutDeletionEightShapeWindowCheck4

/-! The (D=6) local shape inequality for each admissible ternary window.
All (3^9) words are enumerated; the geometry supplies admissibility. -/

namespace PEPSProofs.ReadoutBorn

theorem readoutEight_shapeWindowCheck_all (code : ℕ) (hc : code < 19683) :
    readoutEightWindowCheck code = true := by
  let batch := code / 512
  let shard := batch / 8
  have hShard : shard < 5 := by dsimp [shard, batch]; omega
  have hBatch : batch < 39 := by dsimp [batch]; omega
  have hLow : 512 * batch ≤ code := by dsimp [batch]; omega
  have hHigh : code < 512 * batch + 512 := by dsimp [batch]; omega
  apply readoutEight_shapeCheckRange_sound _ _ hLow hHigh
  have hSplit : batch = 8 * shard + batch % 8 := by dsimp [shard]; omega
  interval_cases shard
  · have h := readoutEightWindowShard0 ⟨batch % 8, Nat.mod_lt _ (by decide)⟩
    have he : 0 + 512 * (batch % 8) = 512 * batch := by omega
    rwa [show 0 + 512 * (⟨batch % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val =
      512 * batch from he] at h
  · have h := readoutEightWindowShard1 ⟨batch % 8, Nat.mod_lt _ (by decide)⟩
    have he : 4096 + 512 * (batch % 8) = 512 * batch := by omega
    rwa [show 4096 + 512 * (⟨batch % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val =
      512 * batch from he] at h
  · have h := readoutEightWindowShard2 ⟨batch % 8, Nat.mod_lt _ (by decide)⟩
    have he : 8192 + 512 * (batch % 8) = 512 * batch := by omega
    rwa [show 8192 + 512 * (⟨batch % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val =
      512 * batch from he] at h
  · have h := readoutEightWindowShard3 ⟨batch % 8, Nat.mod_lt _ (by decide)⟩
    have he : 12288 + 512 * (batch % 8) = 512 * batch := by omega
    rwa [show 12288 + 512 * (⟨batch % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val =
      512 * batch from he] at h
  · have hSize : batch % 8 < 7 := by omega
    have h := readoutEightWindowShard4 ⟨batch % 8, hSize⟩
    have he : 16384 + 512 * (batch % 8) = 512 * batch := by omega
    rwa [show 16384 + 512 * (⟨batch % 8, hSize⟩ : Fin 7).val = 512 * batch from he] at h

/-- The original local real inequality follows from the rational table.
It applies to every admissible window, before any sum on the torus. -/
theorem readoutEight_windowResidual_le (w : ReadoutEightWindow)
    (hvalid : readoutEightWindowValid w = true) :
    readoutEightWindowResidual w ≤
      (if w 4 = 1 then Real.log (99 / 100) else 0) + 1 / 1000000 := by
  let code := readoutEightWordCode w
  have hCheck := readoutEight_shapeWindowCheck_all code.val (by exact code.isLt)
  have hDecode : readoutEightWordDecode code.val = w := funext (readoutEight_wordDecode_code w)
  simp only [readoutEightWindowCheck, hDecode, hvalid, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hCheck
  exact readoutEight_windowResidual_le_of_checked w readoutEight_shapeLogWitnessCheck_all hCheck

end PEPSProofs.ReadoutBorn
