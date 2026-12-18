import PEPSProofs.CheckerboardWhiteGenerationThreeEncoding
import PEPSProofs.CheckerboardWhiteGenerationThreeEast
import PEPSProofs.CheckerboardWhiteGenerationThreeWest
import PEPSProofs.CheckerboardWhiteGenerationThreeOtherArms

/-! The finite third-row bound in the sector chosen by a triangle anchor. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private def triangleSectors (c : Fin 8) : List (ℕ × ℕ) :=
  ([
    [(0,1), (0,2), (1,3), (3,4), (4,5), (5,6)],
    [(0,1), (0,2), (1,3), (3,4)],
    [(0,1), (0,2), (3,4), (4,5)],
    [(0,1), (0,2)],
    [(0,1), (0,2), (1,3), (3,4)],
    [(0,1), (0,2), (3,4), (4,5)],
    [(0,1), (0,2)],
    [(0,1), (0,2)]] : List (List (ℕ × ℕ)))[c.val]!

private theorem whiteTriangle_chunks_of_list (c : Fin 8) (i j : ℕ)
    (hSector : (i,j) ∈ triangleSectors c) (block : Fin 2) :
    checkedWhiteTriangleChunk c i j block = true := by
  fin_cases c
  · change (i,j) ∈ [(0,1), (0,2), (1,3), (3,4), (4,5), (5,6)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_0_0_1 block
    · exact whiteTriangleChunks_0_0_2 block
    · exact whiteTriangleChunks_0_1_3 block
    · exact whiteTriangleChunks_0_3_4 block
    · exact whiteTriangleChunks_0_4_5 block
    · exact whiteTriangleChunks_0_5_6 block
  · change (i,j) ∈ [(0,1), (0,2), (1,3), (3,4)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_1_0_1 block
    · exact whiteTriangleChunks_1_0_2 block
    · exact whiteTriangleChunks_1_1_3 block
    · exact whiteTriangleChunks_1_3_4 block
  · change (i,j) ∈ [(0,1), (0,2), (3,4), (4,5)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_2_0_1 block
    · exact whiteTriangleChunks_2_0_2 block
    · exact whiteTriangleChunks_2_3_4 block
    · exact whiteTriangleChunks_2_4_5 block
  · change (i,j) ∈ [(0,1), (0,2)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_3_0_1 block
    · exact whiteTriangleChunks_3_0_2 block
  · change (i,j) ∈ [(0,1), (0,2), (1,3), (3,4)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_4_0_1 block
    · exact whiteTriangleChunks_4_0_2 block
    · exact whiteTriangleChunks_4_1_3 block
    · exact whiteTriangleChunks_4_3_4 block
  · change (i,j) ∈ [(0,1), (0,2), (3,4), (4,5)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_5_0_1 block
    · exact whiteTriangleChunks_5_0_2 block
    · exact whiteTriangleChunks_5_3_4 block
    · exact whiteTriangleChunks_5_4_5 block
  · change (i,j) ∈ [(0,1), (0,2)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_6_0_1 block
    · exact whiteTriangleChunks_6_0_2 block
  · change (i,j) ∈ [(0,1), (0,2)] at hSector
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hSector
    rcases hSector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact whiteTriangleChunks_7_0_1 block
    · exact whiteTriangleChunks_7_0_2 block

private theorem whiteTriangle_mem_sectors (c : Fin 8) (i j : Fin 8) :
    generationWhiteTriangleSector c i j = true → (i.val,j.val) ∈ triangleSectors c := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem whiteTriangle_sector_indices (c : Fin 8) (i j : ℕ)
    (hSector : generationWhiteTriangleSector c i j = true) :
    i < 8 ∧ j < 8 := by
  have hLen := pairOuterLength_le c
  constructor <;> by_contra! hBounds
  · have hi : (generationOuterPositions c).length ≤ i := by omega
    simp [generationWhiteTriangleSector, List.getElem?_eq_none_iff.mpr hi] at hSector
  · have hj : (generationOuterPositions c).length ≤ j := by omega
    cases hi : (generationOuterPositions c)[i]? <;>
      simp [generationWhiteTriangleSector, List.getElem?_eq_none_iff.mpr hj, hi] at hSector

/-- All deletion patterns at a third-row triangle anchor obey the exact bound. -/
theorem whiteTriangle_all_layouts_le (c : Fin 8) (i j mask : ℕ)
    (hSector : generationWhiteTriangleSector c i j = true)
    (hMask : mask < 2 ^ ((generationOuterPositions c).length - 2)) :
    ∃ cost, generationWhiteTrianglePrice c i j mask = some cost ∧ cost ≤ 5530288815632 := by
  obtain ⟨hi, hj⟩ := whiteTriangle_sector_indices c i j hSector
  exact whiteTriangle_bound_of_chunks c i j mask hSector hMask
    (whiteTriangle_chunks_of_list c i j (whiteTriangle_mem_sectors c ⟨i,hi⟩ ⟨j,hj⟩ hSector))

/-- The bound applies to the original flags whenever the two visible
positions form the appropriate triangle sector. -/
theorem whiteTriangle_all_prices_le (c : Fin 8) (i j : ℕ) (flags : List ℕ)
    (hSector : generationWhiteTriangleSector c i j = true)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hCount : flags.count 1 = 2)
    (hVisible : flags.map (· == 1) = whiteTriangleSelection (generationOuterPositions c).length i j) :
    ∃ cost, generationLocalPrice c 2 flags = some cost ∧ cost ≤ 5530288815632 := by
  obtain ⟨mask, hMask, hSame⟩ := whiteTriangle_has_encoded_layout c i j flags hFlags hCount hVisible
  obtain ⟨cost, hPrice, hBound⟩ := whiteTriangle_all_layouts_le c i j mask hSector hMask
  exact ⟨cost, hSame.symm.trans hPrice, hBound⟩

end PEPSProofs.CheckerboardWhiteGeneration
