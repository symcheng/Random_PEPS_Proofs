import PEPSProofs.GaugeGroupingCoreTrackProduct

/-! Independent physical coordinates on the left, corridor, and right subrectangles. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

private abbrev Sites {V : Type*} (R : Finset V) := {v : V // v ∈ R}

/-- Separate the physical output registers of three disjoint regions. -/
def threeRegionPhysicalSplit {V P : Type*} [DecidableEq V] {R S Q U : Finset V}
    (hu : (R ∪ S) ∪ Q = U) (hRS : Disjoint R S) (hRQ : Disjoint (R ∪ S) Q) :
    (Sites U → P) ≃ (Sites R → P) × (Sites S → P) × (Sites Q → P) :=
  let hE : Sites U ≃ Sites ((R ∪ S) ∪ Q) := Equiv.cast (by rw [hu])
  ((hE.arrowCongr (Equiv.refl P)).trans
    ((Equiv.piFinsetUnion (fun _ : V ↦ P) hRQ).symm.trans
      (((Equiv.piFinsetUnion (fun _ : V ↦ P) hRS).symm.prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))))

/-- Each projection of the split reads the original physical symbol on its actual site. -/
theorem threeRegionPhysicalSplit_apply {V P : Type*} [DecidableEq V] {R S Q U : Finset V}
    (hu : (R ∪ S) ∪ Q = U) (hRS : Disjoint R S) (hRQ : Disjoint (R ∪ S) Q)
    (σ : Sites U → P) :
    threeRegionPhysicalSplit hu hRS hRQ σ =
      ((fun v : Sites R ↦ σ ⟨v.val, hu ▸ Finset.mem_union_left Q (Finset.mem_union_left S v.property)⟩),
        (fun v : Sites S ↦ σ ⟨v.val, hu ▸ Finset.mem_union_left Q (Finset.mem_union_right R v.property)⟩),
        (fun v : Sites Q ↦ σ ⟨v.val, hu ▸ Finset.mem_union_right (R ∪ S) v.property⟩)) := by
  subst U
  let E := Equiv.piFinsetUnion (fun _ : V ↦ P) hRQ
  let F := Equiv.piFinsetUnion (fun _ : V ↦ P) hRS
  let w := E.symm σ
  let q := F.symm w.1
  change (q.1,q.2,w.2) = _
  have hw : E w = σ := E.apply_symm_apply σ
  have hq : F q = w.1 := F.apply_symm_apply w.1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext v
    let vRS : Sites (R∪S) := ⟨v.val,Finset.mem_union_left S v.property⟩
    let vU : Sites ((R∪S)∪Q) := ⟨v.val,Finset.mem_union_left Q vRS.property⟩
    calc
      q.1 v = (F q) vRS := (Equiv.piFinsetUnion_left (fun _ : V ↦ P) hRS v.property vRS.property).symm
      _ = w.1 vRS := congrFun hq vRS
      _ = (E w) vU := (Equiv.piFinsetUnion_left (fun _ : V ↦ P) hRQ vRS.property vU.property).symm
      _ = σ vU := congrFun hw vU
  · funext v
    let vRS : Sites (R∪S) := ⟨v.val,Finset.mem_union_right R v.property⟩
    let vU : Sites ((R∪S)∪Q) := ⟨v.val,Finset.mem_union_left Q vRS.property⟩
    calc
      q.2 v = (F q) vRS := (Equiv.piFinsetUnion_right (fun _ : V ↦ P) hRS v.property vRS.property).symm
      _ = w.1 vRS := congrFun hq vRS
      _ = (E w) vU := (Equiv.piFinsetUnion_left (fun _ : V ↦ P) hRQ vRS.property vU.property).symm
      _ = σ vU := congrFun hw vU
  · funext v
    let vU : Sites ((R∪S)∪Q) := ⟨v.val,Finset.mem_union_right (R∪S) v.property⟩
    exact (Equiv.piFinsetUnion_right (fun _ : V ↦ P) hRQ v.property vU.property).symm.trans (congrFun hw vU)


end PEPSProofs.GaugeGrouping
