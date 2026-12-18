import PEPSProofs.CheckerboardSevenGraphPairSeam

/-! Distribute the exposed labels of a block between its two disjoint pieces. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {x y : V} {R S T : Finset V}
  {B J K M P : Type*} [Fintype P] [Fintype B] [Fintype J] [Fintype K] [Fintype M]

def asRecords (hd : Disjoint R S) :
    SeamLabels G R S D ≃ Records G D R S :=
  (Equiv.subtypeEquivRight (fun _ ↦ (bonds_seam hd).symm)).arrowCongr (Equiv.refl _)

def joinLabels (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    SeamLabels G R T D × SeamLabels G S T D ≃ SeamLabels G (R ∪ S) T D :=
  ((asRecords hr).prodCongr (asRecords hs)).trans
    ((packRecords hr hs hd).trans (asRecords (Finset.disjoint_union_left.mpr ⟨hr,hs⟩)).symm)

theorem read_plug {P : Finset V} (hd : Disjoint R S)
    (k : SeamLabels G R S D) (θ : Rim G P → Fin D) (e : Rim G P) :
    plug k θ e = if h : e.val ∈ bonds G R S then asRecords hd k ⟨e.val,h⟩ else θ e := by
  unfold plug
  by_cases h : e.val ∈ bonds G R S
  · rw [dite_eq_left h, dite_eq_left ((bonds_seam hd).mp h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (mt (bonds_seam hd).mpr h)]

theorem read_join (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (k : SeamLabels G R T D) (l : SeamLabels G S T D) :
    asRecords (Finset.disjoint_union_left.mpr ⟨hr,hs⟩) (joinLabels hr hs hd (k,l)) =
      packRecords hr hs hd (asRecords hr k,asRecords hs l) := by
  simp only [joinLabels, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply]

theorem plug_combine (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (k : SeamLabels G R T D) (l : SeamLabels G S T D)
    (θ : Rim G R → Fin D) (η : Rim G S → Fin D) :
    plug (joinLabels hr hs hd (k,l)) (combine θ η) = combine (plug k θ) (plug l η) := by
  funext e
  have he : e.val ∈ bonds G (R ∪ S) T ↔ e.val ∈ bonds G R T ∨ e.val ∈ bonds G S T := by
    rw [bonds_union, Finset.mem_union]
  rw [read_plug (Finset.disjoint_union_left.mpr ⟨hr,hs⟩), read_join hr hs hd]
  by_cases hu : e.val ∈ bonds G (R ∪ S) T
  · rw [dite_eq_left hu]
    rcases he.mp hu with h | h
    · rw [pack_left hr hs hd _ _ h, combine, dite_eq_left (bonds_rim hr h), read_plug hr]
      symm
      exact dite_eq_left h
    · rw [pack_right hr hs hd _ _ h, combine, dite_eq_right (sides_unique hd e.property
        (bonds_rim hs h)), read_plug hs]
      symm
      exact dite_eq_left h
  · rw [dite_eq_right hu]
    unfold combine
    split
    · rw [read_plug hr]
      symm
      exact dite_eq_right (fun h ↦ hu (he.mpr (Or.inl h)))
    · rw [read_plug hs]
      symm
      exact dite_eq_right (fun h ↦ hu (he.mpr (Or.inr h)))

def repackLabels (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    (SeamLabels G R T D × K) × (SeamLabels G S T D × M) ≃
      SeamLabels G (R ∪ S) T D × (K × M) :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((joinLabels hr hs hd).prodCongr (Equiv.refl _))

omit [Fintype P] [Fintype B] [Fintype K] [Fintype M] in
theorem spread_merge (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (L : K → P → Rim G R → Fin D) (H : M → B → Rim G S → Fin D)
    (o : (SeamLabels G R T D × K) × (SeamLabels G S T D × M)) (b : P × B) :
    spread (R ∪ S) T (merge L H) (repackLabels hr hs hd o) b =
      merge (spread R T L) (spread S T H) o b := by
  exact plug_combine hr hs hd o.1.1 o.2.1 (L o.1.2 b.1) (H o.2.2 b.2)

set_option synthInstance.maxSize 512 in
theorem merge_cost (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (L : K → P → Rim G R → Fin D) (H : M → B → Rim G S → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) (ψ : Input (P × B) J) :
    blockCost (R ∪ S) T (merge L H) s w U r ψ =
      moment (gaussianGraphLaw G D 2)
        (net (R ∪ S) (merge (spread R T L) (spread S T H)) s w U) r ψ := by
  rw [spread_cost]
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  rw [energy_eq, energy_eq, ← ((repackLabels hr hs hd).prodCongr
    (Equiv.refl (Output G D (R ∪ S)))).sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rcases o with ⟨k,σ⟩
  simp only [net, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, spread_merge hr hs hd]

end PEPSProofs.ReadoutBorn.SevenBoundary
