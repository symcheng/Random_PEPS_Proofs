import PEPSProofs.CheckerboardSevenGiftDimerWideTrace00
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace01
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace02
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace03
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace04
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace05
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace06
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace07
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace08
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace09
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace10
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace11
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace12
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace13
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace14
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace15
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace16
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace17
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace18
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace19
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace20
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace21
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace22
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace23
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace24
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace25
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace26
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace27
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace28
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace29
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace30
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace31
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace32
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace33
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace34
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace35
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace36
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace37
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace38
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace39
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace40
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace41
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace42
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace43
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace44
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace45
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace46
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace47
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace48

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private noncomputable def wideSingleGiftDimerTraceDataByDegree : List (List (List (List ℕ × ℚ))) :=
  [[wideSingleGiftTrace00],
   [],
   [wideSingleGiftTrace01],
   [wideSingleGiftTrace02],
   [wideSingleGiftTrace03],
   [wideSingleGiftTrace04],
   [wideSingleGiftTrace05],
   [wideSingleGiftTrace06],
   [wideSingleGiftTrace07],
   [wideSingleGiftTrace08],
   [wideSingleGiftTrace09, wideSingleGiftTrace10],
   [wideSingleGiftTrace11, wideSingleGiftTrace12],
   [wideSingleGiftTrace13, wideSingleGiftTrace14, wideSingleGiftTrace15],
   [wideSingleGiftTrace16, wideSingleGiftTrace17, wideSingleGiftTrace18],
   [wideSingleGiftTrace19, wideSingleGiftTrace20, wideSingleGiftTrace21, wideSingleGiftTrace22, wideSingleGiftTrace23, wideSingleGiftTrace24, wideSingleGiftTrace25],
   [wideSingleGiftTrace26, wideSingleGiftTrace27, wideSingleGiftTrace28, wideSingleGiftTrace29, wideSingleGiftTrace30, wideSingleGiftTrace31, wideSingleGiftTrace32, wideSingleGiftTrace33, wideSingleGiftTrace34],
   [wideSingleGiftTrace35, wideSingleGiftTrace36, wideSingleGiftTrace37, wideSingleGiftTrace38, wideSingleGiftTrace39, wideSingleGiftTrace40, wideSingleGiftTrace41, wideSingleGiftTrace42, wideSingleGiftTrace43, wideSingleGiftTrace44, wideSingleGiftTrace45, wideSingleGiftTrace46, wideSingleGiftTrace47, wideSingleGiftTrace48]]

private noncomputable def wideSingleGiftDimerTraceData : List (List ℕ × ℚ) :=
  wideSingleGiftDimerTraceDataByDegree.flatten.flatten

private theorem wideSingleGiftDimerTraceData_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftDimerTraceData) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp hr
  simp only [wideSingleGiftDimerTraceDataByDegree, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wideSingleGiftTrace00_correct r hr
  · exact wideSingleGiftTrace01_correct r hr
  · exact wideSingleGiftTrace02_correct r hr
  · exact wideSingleGiftTrace03_correct r hr
  · exact wideSingleGiftTrace04_correct r hr
  · exact wideSingleGiftTrace05_correct r hr
  · exact wideSingleGiftTrace06_correct r hr
  · exact wideSingleGiftTrace07_correct r hr
  · exact wideSingleGiftTrace08_correct r hr
  · exact wideSingleGiftTrace09_correct r hr
  · exact wideSingleGiftTrace10_correct r hr
  · exact wideSingleGiftTrace11_correct r hr
  · exact wideSingleGiftTrace12_correct r hr
  · exact wideSingleGiftTrace13_correct r hr
  · exact wideSingleGiftTrace14_correct r hr
  · exact wideSingleGiftTrace15_correct r hr
  · exact wideSingleGiftTrace16_correct r hr
  · exact wideSingleGiftTrace17_correct r hr
  · exact wideSingleGiftTrace18_correct r hr
  · exact wideSingleGiftTrace19_correct r hr
  · exact wideSingleGiftTrace20_correct r hr
  · exact wideSingleGiftTrace21_correct r hr
  · exact wideSingleGiftTrace22_correct r hr
  · exact wideSingleGiftTrace23_correct r hr
  · exact wideSingleGiftTrace24_correct r hr
  · exact wideSingleGiftTrace25_correct r hr
  · exact wideSingleGiftTrace26_correct r hr
  · exact wideSingleGiftTrace27_correct r hr
  · exact wideSingleGiftTrace28_correct r hr
  · exact wideSingleGiftTrace29_correct r hr
  · exact wideSingleGiftTrace30_correct r hr
  · exact wideSingleGiftTrace31_correct r hr
  · exact wideSingleGiftTrace32_correct r hr
  · exact wideSingleGiftTrace33_correct r hr
  · exact wideSingleGiftTrace34_correct r hr
  · exact wideSingleGiftTrace35_correct r hr
  · exact wideSingleGiftTrace36_correct r hr
  · exact wideSingleGiftTrace37_correct r hr
  · exact wideSingleGiftTrace38_correct r hr
  · exact wideSingleGiftTrace39_correct r hr
  · exact wideSingleGiftTrace40_correct r hr
  · exact wideSingleGiftTrace41_correct r hr
  · exact wideSingleGiftTrace42_correct r hr
  · exact wideSingleGiftTrace43_correct r hr
  · exact wideSingleGiftTrace44_correct r hr
  · exact wideSingleGiftTrace45_correct r hr
  · exact wideSingleGiftTrace46_correct r hr
  · exact wideSingleGiftTrace47_correct r hr
  · exact wideSingleGiftTrace48_correct r hr

/-- The products of the two exact independent normalized spectral
expectations, using the verified finite cache when the key is present. -/
noncomputable def wideSingleGiftDimerCertifiedTraceProduct (key : List ℕ) : ℚ :=
  match wideSingleGiftDimerTraceDataByDegree[key.sum]?.bind
    (fun g ↦ g.flatten.find? (fun r ↦ r.1 == key)) with
  | some r => r.2
  | none => dimerCachedTraceTable 7 686 key * dimerCachedTraceTable 2 7 key

theorem wideSingleGiftDimerCertifiedTraceProduct_eq (key : List ℕ) :
    wideSingleGiftDimerCertifiedTraceProduct key =
      dimerCachedTraceTable 7 686 key * dimerCachedTraceTable 2 7 key := by
  unfold wideSingleGiftDimerCertifiedTraceProduct
  split
  · rename_i row hrow
    obtain ⟨g, hg, hf⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp (List.mem_of_find?_eq_some hf)
    have h := wideSingleGiftDimerTraceData_correct row
      (List.mem_flatten.mpr ⟨l, List.mem_flatten.mpr ⟨g, List.mem_of_getElem? hg, hl⟩, hr⟩)
    have hk : row.1 = key := beq_iff_eq.mp (List.find?_some
      (p := fun r : List ℕ × ℚ ↦ r.1 == key) hf)
    rw [← hk]
    exact h.symm
  · rfl

#print axioms wideSingleGiftDimerCertifiedTraceProduct_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
