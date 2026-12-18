import PEPSProofs.LowCornerContact
import PEPSProofs.LowCornerStepSector
import PEPSProofs.LowCornerAlgorithms

/-! The low-dimensional torus theorem and the extension to all dimension
pairs in the flagship observable theorem, with explicit operation budgets. -/

open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.LowCorner

theorem sectors {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (h : Pair D p) : SectorDecay L D p := by
  have hd := h.bounds.1
  let _ : NeZero D := ⟨by omega⟩
  apply sector_of_contact h
  intro U w c x _ _ ho _ hs hf
  exact active_contact c x h U w (torus_degree_four x) ho hs hf

/-- The low-dimensional full-torus approximation, fd:thm:lowcorner. -/
theorem lowCorner (L D p : ℕ) (hL : 3 ≤ L) (h : Pair D p) :
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    letI : NeZero p := ⟨by have := h.bounds.2.2.1; omega⟩
    Guarantees L D p := by
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  let : NeZero p := ⟨by have := h.bounds.2.2.1; omega⟩
  exact of_sectors h (sectors h)

/-- Full observables on the entire flagship range, ext:thm:fullobservables. -/
theorem fullObservables (L D p : ℕ) (hL : 3 ≤ L) (hp : 2 ≤ p) (hD : 2 ≤ D)
    (hne : (p, D) ≠ (2, 2)) :
    letI : NeZero L := ⟨by omega⟩
    letI : Fact (1 < L) := ⟨by omega⟩
    letI : Fact (2 < L) := ⟨by omega⟩
    letI : NeZero p := ⟨by omega⟩
    ObservableGuarantees L D p (paperScale D p) (paperExponent D p) := by
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨by omega⟩
  let : Fact (2 < L) := ⟨by omega⟩
  let : NeZero p := ⟨by omega⟩
  intro m hm
  exact all_outputs hp hD hne (fun h ↦ lowCorner L D p hL h) hm

end PEPSProofs.LowCorner
