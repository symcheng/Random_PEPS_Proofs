import PEPSProofs.ReadoutWickEightPackedRelabelingData
import PEPSProofs.ReadoutWickEightSixCachedOrbitData
import PEPSProofs.ReadoutWickEightSixData

/-! The cached orbit lists agree with the literal deduplicated relabeling lists. -/

namespace PEPSProofs.ReadoutBorn

private def unpackOrbitWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, word =>
      if word = 0 then [] else word % 16777216 :: unpackOrbitWord n (word >>> 24)

/-- The distinct packed target states for one gauge orbit, in the original list order. -/
def wickEightSixCachedOrbit (i : Fin wickEightSixData.size) : List ℕ :=
  (wickEightSixCachedOrbitData.getD i.val []).flatMap (unpackOrbitWord 4)

private def cachedOrbitCheck (i : Fin wickEightSixData.size) : Bool :=
  wickEightSixCachedOrbit i ==
    (wickEightPackedOrbitCodes wickEightPackedRelabelingData
      (wickEightPermCode (wickEightSixRepresentative i))).dedup

/-- Check the exact list equality for four consecutive orbit indices. -/
def wickEightSixCachedOrbitCheckBatch (batch : ℕ) : Bool :=
  (List.finRange 4).all fun j ↦
    if h : 4 * batch + j.val < wickEightSixData.size then
      cachedOrbitCheck ⟨4 * batch + j.val, h⟩
    else true

theorem wickEightSixCachedOrbit_eq_of_batch (i : Fin wickEightSixData.size)
    (h : wickEightSixCachedOrbitCheckBatch (i.val / 4) = true) :
    wickEightSixCachedOrbit i = (wickEightPackedOrbitCodes wickEightPackedRelabelingData
      (wickEightPermCode (wickEightSixRepresentative i))).dedup := by
  let j : Fin 4 := ⟨i.val % 4, by omega⟩
  have hindex : 4 * (i.val / 4) + j.val = i.val := by dsimp [j]; omega
  have hi : 4 * (i.val / 4) + j.val < wickEightSixData.size := by rw [hindex]; exact i.isLt
  unfold wickEightSixCachedOrbitCheckBatch at h
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  rw [dite_eq_left hi] at hj
  have he : (⟨4 * (i.val / 4) + j.val, hi⟩ : Fin wickEightSixData.size) = i := Fin.ext hindex
  rw [he] at hj
  exact beq_iff_eq.mp hj

end PEPSProofs.ReadoutBorn
