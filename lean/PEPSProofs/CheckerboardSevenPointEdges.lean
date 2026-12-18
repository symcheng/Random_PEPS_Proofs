import PEPSProofs.CheckerboardSevenPointSpread
import PEPSProofs.CheckerboardSevenPointFamily

/-! Independent inputs occupy distinct boundary edges not used by the earlier or joining labels. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} [NeZero D] {R S T : Finset V} {v : V} {I : Type*}

def registered (T : Finset V) (e : I ↪ Rim G R)
    (k : Records G D R T) (b : LabelsOf I D) (f : Rim G R) : Fin D :=
  if h : f.val ∈ bonds G R T then k ⟨f.val,h⟩ else Function.extend e b (fun _ ↦ 0) f

theorem registered_bond (T : Finset V) (e : I ↪ Rim G R)
    (k : Records G D R T) (b : LabelsOf I D) (f : Rim G R) (h : f.val ∈ bonds G R T) :
    registered T e k b f = k ⟨f.val,h⟩ := by
  exact dite_eq_left h

theorem registered_input (T : Finset V) (e : I ↪ Rim G R)
    (k : Records G D R T) (b : LabelsOf I D) (i : I) (h : (e i).val ∉ bonds G R T) :
    registered T e k b (e i) = b i := by
  rw [registered, dite_eq_right h, e.injective.extend_apply]

theorem registered_else (T : Finset V) (e : I ↪ Rim G R)
    (k : Records G D R T) (b : LabelsOf I D) (f : Rim G R)
    (h : f.val ∉ bonds G R T) (ho : f ∉ Set.range e) :
    registered T e k b f = 0 := by
  rw [registered, dite_eq_right h]
  exact Function.extend_apply' _ _ f ho

theorem registered_distinct (hr : Disjoint R T) (e : I ↪ Rim G R)
    (he : ∀ i, (e i).val ∉ bonds G R T) : Distinct (registered (D := D) T e) := by
  rintro ⟨k,b⟩ ⟨m,c⟩ h
  change registered T e k b = registered T e m c at h
  refine Prod.ext (funext fun f ↦ ?_) (funext fun i ↦ ?_)
  · have hh := congrFun h ⟨f.val,bonds_rim hr f.property⟩
    rw [registered_bond _ _ _ _ _ f.property, registered_bond _ _ _ _ _ f.property] at hh
    exact hh
  have hh := congrFun h (e i)
  rwa [registered_input _ _ _ _ _ (he i), registered_input _ _ _ _ _ (he i)] at hh

theorem registered_clear (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (e : I ↪ Rim G R) (he : ∀ i, (e i).val ∉ bonds G R (S ∪ T))
    (k : Records G D R T) (b : LabelsOf I D) (f : Rim G R) (hf : Cross R S f.val) :
    registered T e k b f = 0 := by
  have hb := (bonds_seam hd).mpr hf
  have hx := bonds_disjoint (G := G) hd.symm hr.symm hs
  rw [bonds_rev G S R, bonds_rev G T R] at hx
  refine registered_else T e k b f (Finset.disjoint_left.mp hx hb) ?_
  rintro ⟨i,rfl⟩
  apply he i
  rw [bonds_rev, bonds_union, bonds_rev G S R]
  exact Finset.mem_union_left _ hb

theorem registered_zero (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (e : I ↪ Rim G R) (he : ∀ i, (e i).val ∉ bonds G R (S ∪ T))
    (k : Records G D R T) (b : LabelsOf I D) :
    plug (R := R) (S := S) (fun _ ↦ 0) (registered T e k b) = registered T e k b := by
  funext f
  unfold plug
  split
  · exact (registered_clear hr hs hd e he k b f ‹_›).symm
  rfl

theorem registered_separate (hr : Disjoint R T) (e : I ↪ Rim G R)
    (he : ∀ i, (e i).val ∉ bonds G R (S ∪ T)) : Distinct (registered (D := D) T e) := by
  refine registered_distinct hr e fun i h ↦ he i ?_
  rw [bonds_rev, bonds_union, bonds_rev G T R]
  exact Finset.mem_union_right _ h

end PEPSProofs.ReadoutBorn.SevenBoundary
