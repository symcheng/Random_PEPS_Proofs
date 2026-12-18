import PEPSProofs.ReadoutSeedBoundaryRegisters
import Mathlib.MeasureTheory.Constructions.Pi

/-! The three fixed vertices can be collected as a dependent triple,
preserving the full product law and their graph labels. -/

open MeasureTheory

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def seedVertexTriple (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ≃ SeedRemaining (G := G) ({a, b, c} : Finset V) := by
  let f : Fin 3 → SeedRemaining (G := G) ({a, b, c} : Finset V) := fun i ↦
    ⟨![a, b, c] i, by fin_cases i <;> simp [seedCut]⟩
  have hi : Function.Injective f := by
    intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hs : Function.Surjective f := by
    intro v
    have hv : v.val ∈ ({a, b, c} : Finset V) := by simpa only [seedCut, Finset.mem_compl, not_not] using v.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv
    · exact ⟨0, Subtype.ext hv.symm⟩
    · exact ⟨1, Subtype.ext hv.symm⟩
    · exact ⟨2, Subtype.ext hv.symm⟩
  exact Equiv.ofBijective f ⟨hi, hs⟩

omit [DecidableRel G.Adj] in
theorem seedVertexTriple_zero (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (seedVertexTriple (G := G) a b c hab hac hbc 0).val = a := rfl

omit [DecidableRel G.Adj] in
theorem seedVertexTriple_one (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (seedVertexTriple (G := G) a b c hab hac hbc 1).val = b := rfl

omit [DecidableRel G.Adj] in
theorem seedVertexTriple_two (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (seedVertexTriple (G := G) a b c hab hac hbc 2).val = c := rfl

def seedDependentTriple {A : Fin 3 → Type*} : (∀ i, A i) ≃ A 0 × (A 1 × A 2) :=
  (Fin.insertNthEquiv A 0).symm.trans ((Equiv.refl _).prodCongr (piFinTwoEquiv _))

theorem seedDependentTriple_apply {A : Fin 3 → Type*} (f : ∀ i, A i) :
    seedDependentTriple f = (f 0, f 1, f 2) := rfl

theorem seedDependentTriple_measurePreserving {A : Fin 3 → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (seedDependentTriple (A := A)) (Measure.pi μ) ((μ 0).prod ((μ 1).prod (μ 2))) :=
  ((MeasurePreserving.id (μ 0)).prod (measurePreserving_piFinTwo (fun i ↦ μ (Fin.succAbove 0 i)))).comp
    (measurePreserving_piFinSuccAbove μ 0)

def seedBoundaryTriples (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (D : ℕ) :
    ((seedCut (G := G) ({a, b, c} : Finset V)).BoundaryEdge → Fin D) ≃
      let e := seedVertexTriple (G := G) a b c hab hac hbc
      (SeedBoundaryAt {a,b,c} (e 0) → Fin D) ×
        ((SeedBoundaryAt {a,b,c} (e 1) → Fin D) × (SeedBoundaryAt {a,b,c} (e 2) → Fin D)) :=
  (seedBoundaryGroupLabels _).trans
    ((Equiv.piCongrLeft' _ (seedVertexTriple (G := G) a b c hab hac hbc).symm).trans seedDependentTriple)

end PEPSProofs.ReadoutBorn
