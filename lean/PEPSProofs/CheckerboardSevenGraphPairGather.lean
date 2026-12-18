import PEPSProofs.CheckerboardSevenGraphPairOutside
import PEPSProofs.CheckerboardSevenPointEdges

/-! Keep all incoming labels while absorbing the exposed joining edges into the earlier labels. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {x y : V} {R S T : Finset V}
  {B J K M : Type*} [Fintype B] [Fintype J] [Fintype K] [Fintype M]
  {I : Type*} [Fintype I] [DecidableEq I]

theorem net_reindex {L : K → B → Rim G R → Fin D} {H : M → B → Rim G R → Fin D}
    (p : K ≃ M) (he : ∀ k b, H (p k) b = L k b)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) (ψ : Input B J) :
    moment (gaussianGraphLaw G D 2) (net R L s w U) r ψ =
      moment (gaussianGraphLaw G D 2) (net R H s w U) r ψ := by
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  rw [energy_eq, energy_eq, ← (p.prodCongr (Equiv.refl (Output G D R))).sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rcases o with ⟨k,σ⟩
  simp only [net, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, he]

variable [NeZero D]

omit [Fintype I] [DecidableEq I] in
theorem registered_gather (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (e : I ↪ Rim G R) (l : SeamLabels G R S D × Records G D R T) (b : LabelsOf I D) :
    registered (S ∪ T) e (gather hr hs hd l) b = spread R S (registered T e) l b := by
  rcases l with ⟨μ,k⟩
  funext f
  have hu : f.val ∈ bonds G R (S ∪ T) ↔ f.val ∈ bonds G R S ∨ f.val ∈ bonds G R T := by
    rw [bonds_rev G R (S ∪ T), bonds_union, Finset.mem_union, bonds_rev G S R, bonds_rev G T R]
  simp only [spread,plug]
  split
  · rename_i hc
    rw [registered_bond _ _ _ _ _ (hu.mpr (.inl ((bonds_seam hd).mpr hc)))]
    exact gather_seam hr hs hd μ k ⟨f.val,hc⟩ _
  · rename_i hc
    by_cases ht : f.val ∈ bonds G R T
    · rw [registered_bond _ _ _ _ _ (hu.mpr (.inr ht)), registered_bond _ _ _ _ _ ht]
      exact gather_prior hr hs hd μ k ⟨f.val,ht⟩ _
    have hn : f.val ∉ bonds G R (S ∪ T) := fun h ↦ hc ((bonds_seam hd).mp ((hu.mp h).resolve_right ht))
    rw [registered, registered, dite_eq_right hn, dite_eq_right ht]

theorem registered_cost (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (e : I ↪ Rim G R) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) (ψ : Input (LabelsOf I D) J) :
    blockCost R S (registered T e) (scaleAt D (powers G R T + (bonds G R S).card)) w U r ψ =
      moment (gaussianGraphLaw G D 2)
        (net R (registered (S ∪ T) e) (scaleAt D (powers G R (S ∪ T))) w U) r ψ := by
  rw [spread_cost, ← powers_collect hr hs hd]
  exact net_reindex (gather hr hs hd) (registered_gather hr hs hd e) _ _ _ _ _

set_option synthInstance.maxSize 512 in
theorem paired_gather {U : Finset V} (hr : Disjoint R T) (hs : Disjoint S T)
    (hu : Disjoint U T) (hru : Disjoint R U) (hsu : Disjoint S U) (hd : Disjoint R S)
    (e : I ↪ Rim G S) (w : V → Fin 2 → ℝ) (A : Finset V) (r : ℝ) (ψ : Input (LabelsOf I D) J) :
    blockCost (R ∪ S) U (merge (start R T) (registered T e))
      (scaleAt D (powers G (R ∪ S) T + (bonds G (R ∪ S) U).card)) w A r (attach ψ vacuum) =
      moment (gaussianGraphLaw G D 2)
        (net (R ∪ S) (merge (start R (U ∪ T)) (registered (U ∪ T) e))
          (scaleAt D (powers G (R ∪ S) (U ∪ T))) w A) r (attach ψ vacuum) := by
  rw [merge_cost hru hsu hd,
    ← powers_collect (Finset.disjoint_union_left.mpr ⟨hr,hs⟩) hu (Finset.disjoint_union_left.mpr ⟨hru,hsu⟩)]
  refine net_reindex ((gather hr hu hru).prodCongr (gather hs hu hsu)) ?_ _ _ _ _ _
  rintro ⟨⟨μ,k⟩,⟨ν,l⟩⟩ ⟨⟨⟩,b⟩
  simp only [merge, Equiv.prodCongr_apply, Prod.map_apply, start_gather hr hu hru,
    registered_gather hs hu hsu]
  rfl

end PEPSProofs.ReadoutBorn.SevenBoundary
