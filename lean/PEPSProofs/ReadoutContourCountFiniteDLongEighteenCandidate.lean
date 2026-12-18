import PEPSProofs.ReadoutContourCountFiniteDLongEighteenCompletion
import PEPSProofs.ReadoutContourCountFiniteDLongCandidateBounds

/-! Use the checked eighteen-turn cap in the manuscript-radius series
comparison. The finite prefix and long rate table are the remaining
certificate data. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.ContourMemoryData

theorem polygonSeries_le_of_prefix_and_seed_certificate {n : ℕ} (data : ContourMemoryData n)
    {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ}
    (hTable : data.checkSeed 40 rows weight 269385 100000 = true)
    (hWeight : (weight data.start : ℝ) ≤ (1684 / 1000 : ℝ) * (269385 / 100000 : ℝ) ^ 40)
    (hPrefix : (∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^
      (2 * k + 4)) ≤ 3032 / 100000) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 :=
  data.polygonSeries_le_of_candidate_certificate hTable hWeight manuscript_eighteen_turn_cap hPrefix

end PEPSProofs.ReadoutBorn.ContourMemoryData
