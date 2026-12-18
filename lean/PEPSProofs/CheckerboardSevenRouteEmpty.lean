import PEPSProofs.CheckerboardSevenRouteDimer

/-! The empty remaining region has unit moment for every admissible stock. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem vacant_entry (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (L : Records G 7 ∅ T → LabelsOf I 7 → Rim G ∅ → Fin 7)
    (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G 7 2)
    (o : Records G 7 ∅ T × Output G 7 ∅) (b : LabelsOf I 7) :
    net ∅ L (scaleAt 7 (powers G ∅ T)) w U z o b = 1 := by
  let : IsEmpty (Core G ∅) := ⟨fun e ↦ Finset.notMem_empty _ e.property.1⟩
  rw [net, graphOpenRegionNetwork_eq_sum_internal]
  simp [powers,middle,bonds,scaleAt]

theorem vacant_stock (T : Finset V) (e : I ↪ Rim G ∅)
    (h : V → Option (Fin 2)) (U : Finset V) :
    stocked T e h U = 1 := by
  let _ : IsEmpty I := ⟨fun i ↦ by simpa [IsRegionBoundaryEdge] using (e i).property⟩
  let _ : IsEmpty ↥(bonds G ∅ T) := ⟨fun a ↦ by simpa [bonds] using a.property⟩
  rw [stocked_integral]
  simp_rw [← net_moment]
  simp [moment, energy_eq, vacant_entry, family, readoutInverseEnergy]

def hits (a : ManyBody.Edge G) (v : V) : ℕ :=
  if a.val.1 = v ∨ a.val.2 = v then 1 else 0

def incomingCount (e : I ↪ Rim G R) (v : V) : ℕ := ∑ i, hits (e i).val v

def Accounts (T : Finset V) (e : I ↪ Rim G R) (p : V → ℕ) : Prop :=
  (∀ i, (e i).val ∉ bonds G R T) ∧ ∀ v ∈ R, incomingCount e v = p v

def Budget (G : SimpleGraph V) [DecidableRel G.Adj] (T R : Finset V)
    (p : V → ℕ) (h : V → Option (Fin 2)) (r : ℝ≥0∞) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (f : J ↪ Rim G R), Accounts T f p →
    stockedPair T f h ≤ r

theorem budget_empty (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (p : V → ℕ) (h : V → Option (Fin 2)) :
    Budget G T ∅ p h 1 := by
  intro J _ _ f _
  rw [stockedPair, vacant_stock, vacant_stock, one_mul]

theorem budget_begin {W : Finset V} {h : V → Option (Fin 2)} {r : ℝ≥0∞}
    (hb : Budget G T (W \ T) 0 h r) : activePair G T W h ≤ r := by
  rw [activePair, stocked_empty rfl, stocked_empty rfl]
  exact hb (noInputs G _) ⟨fun i ↦ i.elim,fun v _ ↦ by simp [incomingCount]⟩

end PEPSProofs.ReadoutBorn.SevenBoundary
