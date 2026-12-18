import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace00
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace01
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace02
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace03
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace04
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace05
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace06
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace07
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace08
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace09
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace10
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace11
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace12
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace13
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace14
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace15
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace16
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace17
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace18
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace19
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace20
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace21
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace22
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace23
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace24
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace25
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace26
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace27
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace28
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace29
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace30
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace31
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace32
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace33
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace34
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace35
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace36
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace37
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace38
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace39
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace40
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace41
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace42
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace43
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace44
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace45
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace46
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace47
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace48

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private noncomputable def narrowSingleGiftDimerTraceDataByDegree : List (List (List (List ℕ × ℚ))) :=
  [[narrowSingleGiftTrace00],
   [],
   [narrowSingleGiftTrace01],
   [narrowSingleGiftTrace02],
   [narrowSingleGiftTrace03],
   [narrowSingleGiftTrace04],
   [narrowSingleGiftTrace05],
   [narrowSingleGiftTrace06],
   [narrowSingleGiftTrace07],
   [narrowSingleGiftTrace08],
   [narrowSingleGiftTrace09, narrowSingleGiftTrace10],
   [narrowSingleGiftTrace11, narrowSingleGiftTrace12],
   [narrowSingleGiftTrace13, narrowSingleGiftTrace14, narrowSingleGiftTrace15],
   [narrowSingleGiftTrace16, narrowSingleGiftTrace17, narrowSingleGiftTrace18],
   [narrowSingleGiftTrace19, narrowSingleGiftTrace20, narrowSingleGiftTrace21, narrowSingleGiftTrace22, narrowSingleGiftTrace23, narrowSingleGiftTrace24, narrowSingleGiftTrace25],
   [narrowSingleGiftTrace26, narrowSingleGiftTrace27, narrowSingleGiftTrace28, narrowSingleGiftTrace29, narrowSingleGiftTrace30, narrowSingleGiftTrace31, narrowSingleGiftTrace32, narrowSingleGiftTrace33, narrowSingleGiftTrace34],
   [narrowSingleGiftTrace35, narrowSingleGiftTrace36, narrowSingleGiftTrace37, narrowSingleGiftTrace38, narrowSingleGiftTrace39, narrowSingleGiftTrace40, narrowSingleGiftTrace41, narrowSingleGiftTrace42, narrowSingleGiftTrace43, narrowSingleGiftTrace44, narrowSingleGiftTrace45, narrowSingleGiftTrace46, narrowSingleGiftTrace47, narrowSingleGiftTrace48]]

private noncomputable def narrowSingleGiftDimerTraceData : List (List ℕ × ℚ) :=
  narrowSingleGiftDimerTraceDataByDegree.flatten.flatten

private theorem narrowSingleGiftDimerTraceData_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftDimerTraceData) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp hr
  simp only [narrowSingleGiftDimerTraceDataByDegree, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact narrowSingleGiftTrace00_correct r hr
  · exact narrowSingleGiftTrace01_correct r hr
  · exact narrowSingleGiftTrace02_correct r hr
  · exact narrowSingleGiftTrace03_correct r hr
  · exact narrowSingleGiftTrace04_correct r hr
  · exact narrowSingleGiftTrace05_correct r hr
  · exact narrowSingleGiftTrace06_correct r hr
  · exact narrowSingleGiftTrace07_correct r hr
  · exact narrowSingleGiftTrace08_correct r hr
  · exact narrowSingleGiftTrace09_correct r hr
  · exact narrowSingleGiftTrace10_correct r hr
  · exact narrowSingleGiftTrace11_correct r hr
  · exact narrowSingleGiftTrace12_correct r hr
  · exact narrowSingleGiftTrace13_correct r hr
  · exact narrowSingleGiftTrace14_correct r hr
  · exact narrowSingleGiftTrace15_correct r hr
  · exact narrowSingleGiftTrace16_correct r hr
  · exact narrowSingleGiftTrace17_correct r hr
  · exact narrowSingleGiftTrace18_correct r hr
  · exact narrowSingleGiftTrace19_correct r hr
  · exact narrowSingleGiftTrace20_correct r hr
  · exact narrowSingleGiftTrace21_correct r hr
  · exact narrowSingleGiftTrace22_correct r hr
  · exact narrowSingleGiftTrace23_correct r hr
  · exact narrowSingleGiftTrace24_correct r hr
  · exact narrowSingleGiftTrace25_correct r hr
  · exact narrowSingleGiftTrace26_correct r hr
  · exact narrowSingleGiftTrace27_correct r hr
  · exact narrowSingleGiftTrace28_correct r hr
  · exact narrowSingleGiftTrace29_correct r hr
  · exact narrowSingleGiftTrace30_correct r hr
  · exact narrowSingleGiftTrace31_correct r hr
  · exact narrowSingleGiftTrace32_correct r hr
  · exact narrowSingleGiftTrace33_correct r hr
  · exact narrowSingleGiftTrace34_correct r hr
  · exact narrowSingleGiftTrace35_correct r hr
  · exact narrowSingleGiftTrace36_correct r hr
  · exact narrowSingleGiftTrace37_correct r hr
  · exact narrowSingleGiftTrace38_correct r hr
  · exact narrowSingleGiftTrace39_correct r hr
  · exact narrowSingleGiftTrace40_correct r hr
  · exact narrowSingleGiftTrace41_correct r hr
  · exact narrowSingleGiftTrace42_correct r hr
  · exact narrowSingleGiftTrace43_correct r hr
  · exact narrowSingleGiftTrace44_correct r hr
  · exact narrowSingleGiftTrace45_correct r hr
  · exact narrowSingleGiftTrace46_correct r hr
  · exact narrowSingleGiftTrace47_correct r hr
  · exact narrowSingleGiftTrace48_correct r hr

/-- The products of the two exact independent normalized spectral
expectations, using the verified finite cache when the key is present. -/
noncomputable def narrowSingleGiftDimerCertifiedTraceProduct (key : List ℕ) : ℚ :=
  match narrowSingleGiftDimerTraceDataByDegree[key.sum]?.bind
    (fun g ↦ g.flatten.find? (fun r ↦ r.1 == key)) with
  | some r => r.2
  | none => dimerCachedTraceTable 7 14 key * dimerCachedTraceTable 2 7 key

theorem narrowSingleGiftDimerCertifiedTraceProduct_eq (key : List ℕ) :
    narrowSingleGiftDimerCertifiedTraceProduct key =
      dimerCachedTraceTable 7 14 key * dimerCachedTraceTable 2 7 key := by
  unfold narrowSingleGiftDimerCertifiedTraceProduct
  split
  · rename_i row hrow
    obtain ⟨g, hg, hf⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp (List.mem_of_find?_eq_some hf)
    have h := narrowSingleGiftDimerTraceData_correct row
      (List.mem_flatten.mpr ⟨l, List.mem_flatten.mpr ⟨g, List.mem_of_getElem? hg, hl⟩, hr⟩)
    have hk : row.1 = key := beq_iff_eq.mp (List.find?_some
      (p := fun r : List ℕ × ℚ ↦ r.1 == key) hf)
    rw [← hk]
    exact h.symm
  · rfl

#print axioms narrowSingleGiftDimerCertifiedTraceProduct_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
