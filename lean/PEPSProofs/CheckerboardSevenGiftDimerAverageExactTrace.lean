import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace00
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace01
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace02
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace03
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace04
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace05
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace06
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace07
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace08
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace09
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace10
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace11
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace12
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace13
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace14
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace15
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace16
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace17
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace18
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace19
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace20
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace21
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace22
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace23
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace24
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace25
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace26
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace27
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace28
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace29
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace30
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace31
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace32
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace33
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace34
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace35
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace36
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace37
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace38
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace39
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace40
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace41
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace42
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace43
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace44
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace45
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace46
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace47
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace48

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private def singleGiftDimerTraceDataByDegree : List (List (List (List ℕ × ℚ))) :=
  [[singleGiftDimerTraceValues00],
   [],
   [singleGiftDimerTraceValues01],
   [singleGiftDimerTraceValues02],
   [singleGiftDimerTraceValues03],
   [singleGiftDimerTraceValues04],
   [singleGiftDimerTraceValues05],
   [singleGiftDimerTraceValues06],
   [singleGiftDimerTraceValues07],
   [singleGiftDimerTraceValues08],
   [singleGiftDimerTraceValues09, singleGiftDimerTraceValues10],
   [singleGiftDimerTraceValues11, singleGiftDimerTraceValues12],
   [singleGiftDimerTraceValues13, singleGiftDimerTraceValues14, singleGiftDimerTraceValues15],
   [singleGiftDimerTraceValues16, singleGiftDimerTraceValues17, singleGiftDimerTraceValues18],
   [singleGiftDimerTraceValues19, singleGiftDimerTraceValues20, singleGiftDimerTraceValues21, singleGiftDimerTraceValues22, singleGiftDimerTraceValues23, singleGiftDimerTraceValues24, singleGiftDimerTraceValues25],
   [singleGiftDimerTraceValues26, singleGiftDimerTraceValues27, singleGiftDimerTraceValues28, singleGiftDimerTraceValues29, singleGiftDimerTraceValues30, singleGiftDimerTraceValues31, singleGiftDimerTraceValues32, singleGiftDimerTraceValues33, singleGiftDimerTraceValues34],
   [singleGiftDimerTraceValues35, singleGiftDimerTraceValues36, singleGiftDimerTraceValues37, singleGiftDimerTraceValues38, singleGiftDimerTraceValues39, singleGiftDimerTraceValues40, singleGiftDimerTraceValues41, singleGiftDimerTraceValues42, singleGiftDimerTraceValues43, singleGiftDimerTraceValues44, singleGiftDimerTraceValues45, singleGiftDimerTraceValues46, singleGiftDimerTraceValues47, singleGiftDimerTraceValues48]]

private def singleGiftDimerTraceData : List (List ℕ × ℚ) :=
  singleGiftDimerTraceDataByDegree.flatten.flatten

private theorem singleGiftDimerTraceData_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceData) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp hr
  simp only [singleGiftDimerTraceDataByDegree, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact singleGiftDimerTraceValues00_correct r hr
  · exact singleGiftDimerTraceValues01_correct r hr
  · exact singleGiftDimerTraceValues02_correct r hr
  · exact singleGiftDimerTraceValues03_correct r hr
  · exact singleGiftDimerTraceValues04_correct r hr
  · exact singleGiftDimerTraceValues05_correct r hr
  · exact singleGiftDimerTraceValues06_correct r hr
  · exact singleGiftDimerTraceValues07_correct r hr
  · exact singleGiftDimerTraceValues08_correct r hr
  · exact singleGiftDimerTraceValues09_correct r hr
  · exact singleGiftDimerTraceValues10_correct r hr
  · exact singleGiftDimerTraceValues11_correct r hr
  · exact singleGiftDimerTraceValues12_correct r hr
  · exact singleGiftDimerTraceValues13_correct r hr
  · exact singleGiftDimerTraceValues14_correct r hr
  · exact singleGiftDimerTraceValues15_correct r hr
  · exact singleGiftDimerTraceValues16_correct r hr
  · exact singleGiftDimerTraceValues17_correct r hr
  · exact singleGiftDimerTraceValues18_correct r hr
  · exact singleGiftDimerTraceValues19_correct r hr
  · exact singleGiftDimerTraceValues20_correct r hr
  · exact singleGiftDimerTraceValues21_correct r hr
  · exact singleGiftDimerTraceValues22_correct r hr
  · exact singleGiftDimerTraceValues23_correct r hr
  · exact singleGiftDimerTraceValues24_correct r hr
  · exact singleGiftDimerTraceValues25_correct r hr
  · exact singleGiftDimerTraceValues26_correct r hr
  · exact singleGiftDimerTraceValues27_correct r hr
  · exact singleGiftDimerTraceValues28_correct r hr
  · exact singleGiftDimerTraceValues29_correct r hr
  · exact singleGiftDimerTraceValues30_correct r hr
  · exact singleGiftDimerTraceValues31_correct r hr
  · exact singleGiftDimerTraceValues32_correct r hr
  · exact singleGiftDimerTraceValues33_correct r hr
  · exact singleGiftDimerTraceValues34_correct r hr
  · exact singleGiftDimerTraceValues35_correct r hr
  · exact singleGiftDimerTraceValues36_correct r hr
  · exact singleGiftDimerTraceValues37_correct r hr
  · exact singleGiftDimerTraceValues38_correct r hr
  · exact singleGiftDimerTraceValues39_correct r hr
  · exact singleGiftDimerTraceValues40_correct r hr
  · exact singleGiftDimerTraceValues41_correct r hr
  · exact singleGiftDimerTraceValues42_correct r hr
  · exact singleGiftDimerTraceValues43_correct r hr
  · exact singleGiftDimerTraceValues44_correct r hr
  · exact singleGiftDimerTraceValues45_correct r hr
  · exact singleGiftDimerTraceValues46_correct r hr
  · exact singleGiftDimerTraceValues47_correct r hr
  · exact singleGiftDimerTraceValues48_correct r hr

/-- The products of the two exact independent normalized spectral
expectations, using the verified finite cache when the key is present. -/
def singleGiftDimerCertifiedTraceProduct (key : List ℕ) : ℚ :=
  match singleGiftDimerTraceDataByDegree[key.sum]?.bind
    (fun g ↦ g.flatten.find? (fun r ↦ r.1 == key)) with
  | some r => r.2
  | none => dimerCachedTraceTable 7 98 key * dimerCachedTraceTable 2 7 key

theorem singleGiftDimerCertifiedTraceProduct_eq (key : List ℕ) :
    singleGiftDimerCertifiedTraceProduct key =
      dimerCachedTraceTable 7 98 key * dimerCachedTraceTable 2 7 key := by
  unfold singleGiftDimerCertifiedTraceProduct
  split
  · rename_i row hrow
    obtain ⟨g, hg, hf⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp (List.mem_of_find?_eq_some hf)
    have h := singleGiftDimerTraceData_correct row
      (List.mem_flatten.mpr ⟨l, List.mem_flatten.mpr ⟨g, List.mem_of_getElem? hg, hl⟩, hr⟩)
    have hk : row.1 = key := beq_iff_eq.mp (List.find?_some
      (p := fun r : List ℕ × ℚ ↦ r.1 == key) hf)
    rw [← hk]
    exact h.symm
  · rfl

#print axioms singleGiftDimerCertifiedTraceProduct_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
