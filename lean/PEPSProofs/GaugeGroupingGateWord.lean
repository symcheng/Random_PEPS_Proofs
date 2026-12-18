import PEPSProofs.GaugeGroupingDigitGateTile
import QICLean.Kraus.Word

/-! Concatenation and reversal of checked native track words. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

/-- Concatenating two gate words composes their exact three-track maps. -/
theorem gateStripProduct_append {d n m : ℕ} (g : Fin n → GateTileInstruction d)
    (h : Fin m → GateTileInstruction d) :
    gateStripProduct (n + m) (Fin.append g h) = gateStripProduct m h * gateStripProduct n g := by
  rw [gateStripProduct_eq_list, List.ofFn_add, List.reverse_append, List.map_append, List.prod_append]
  simp only [Fin.append_left', Fin.append_right, gateStripProduct_eq_list]

/-- Transposing a tile exchanges its two sets of track indices. -/
theorem gateTileTrackMatrix_transpose {d : ℕ} (upper : Bool)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    gateTileTrackMatrix upper Gᵀ = (gateTileTrackMatrix upper G)ᵀ := by
  ext y x
  simp only [gateTileTrackMatrix, Matrix.transpose_apply]
  by_cases h : (gateTileTrackData upper x).2 = (gateTileTrackData upper y).2
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Reversing the spatial order and transposing each tile gives the opposite-direction map. -/
theorem gateStripProduct_reverse_transpose {d n : ℕ} (g : Fin n → GateTileInstruction d) :
    gateStripProduct n (fun i ↦ ((g i.rev).1, (g i.rev).2ᵀ)) = (gateStripProduct n g)ᵀ := by
  let trans (G : GateTileInstruction d) : GateTileInstruction d := (G.1, G.2ᵀ)
  have hword : List.ofFn (fun i : Fin n ↦ ((g i.rev).1, (g i.rev).2ᵀ)) =
      (List.ofFn g).reverse.map trans := by
    rw [List.ofFn_reverse, List.map_ofFn]
    rfl
  rw [gateStripProduct_eq_list, hword, ← List.map_reverse, List.reverse_reverse,
    gateStripProduct_eq_list, Matrix.transpose_list_prod]
  simp only [← List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, trans,
    gateTileTrackMatrix_transpose]

end PEPSProofs.GaugeGrouping
