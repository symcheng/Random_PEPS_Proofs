import PEPSProofs.CheckerboardSevenActivateColumn
import PEPSProofs.CheckerboardSevenOpenShared

/-! For the product bound it suffices to activate all vertices on both copies of the segment. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS
open PEPSProofs.FrontierFive.Cut
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {K B : Type*} [Fintype K]

theorem column_grow (v : V) (h : V → Option (Fin 2))
    (U : Finset V) (L : K → B → c.BoundaryEdge → Fin D) (s : ℂ) (b : B)
    {r : ℝ} (hr : 1 ≤ r) :
    columnMoment (gaussianGraphLaw G D 2) (kernel c L s (effectWeight 0 h) U) r b ≤
      columnMoment (gaussianGraphLaw G D 2) (kernel c L s (effectWeight 0 h) (insert v U)) r b := by
  by_cases hv : v ∈ U
  · rw [Finset.insert_eq_of_mem hv]
  by_cases hc : v ∉ c.removed
  · exact column_insert (c := c) ⟨v,hc⟩ h hv L s b hr
  have he : kernel c L s (effectWeight 0 h) U = kernel c L s (effectWeight 0 h) (insert v U) := by
    funext z o a
    unfold kernel
    refine congrArg (fun M ↦ s * M o.2 (L o.1 a)) (cutAmplitude_congr c (fun _ ↦ rfl) ?_)
    intro u
    have hn : u.val ≠ v := fun e ↦ hc (e ▸ u.property)
    simp [hn]
  rw [he]

attribute [local instance] closedLabels openLabels labelPair labelOutput

theorem charge_mono (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V)
    (h : V → Option (Fin 2)) : Monotone (charge G T W h) := by
  intro U Z hu
  have step (A : Finset V) (v : V) : charge G T W h A ≤ charge G T W h (insert v A) := by
    unfold charge testKernel
    exact column_grow (c := seedCut (G := G) (W \ T)ᶜ) v h A (labels (earlier G T W) 7)
      (Real.sqrt (denominator (earlier G T W) 7) : ℂ)⁻¹ (fun _ ↦ 0)
      (by norm_num : (1 : ℝ) ≤ 8 / 3)
  suffices ∀ A : Finset V, charge G T W h U ≤ charge G T W h (A ∪ U) by
    simpa only [Finset.union_eq_left.mpr hu] using this Z
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert v A _ ih =>
    rw [Finset.insert_union]
    exact ih.trans (step _ v)

open CheckerboardSeven
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem shared_active {T W : Finset TV} (ht : T ⊆ W)
    (H : Finset TV) (y : H → Fin 2) {A Z : ℝ≥0∞}
    (h : charge Γ T W (history H y) Finset.univ * charge Γ T W (fun _ ↦ none) Finset.univ ≤ A * Z)
    (B : Finset TV) : Shared H y B T W A Z := by
  apply shared_of_charge ht
  exact (mul_le_mul' (charge_mono Γ T W _ (Finset.subset_univ _))
    (charge_mono Γ T W _ (Finset.subset_univ _))).trans h

end PEPSProofs.ReadoutBorn.SevenBoundary
