import PEPSProofs.AmplitudeFinitePowersDiagonal
import PEPSProofs.AmplitudeFinitePowersBoundary

/-! Pin constraints for two replicas with arbitrary fixed exterior tensors. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}

/-- A pin is any vertex outside O. The complement of the internal edges carries
the two copies of the virtual labels that remain after summing inside O. -/
abbrev PinEdge (G : SimpleGraph V) (O : Finset V) := {e : Edge G // ¬(e.val.1 ∈ O ∧ e.val.2 ∈ O)}
abbrev PinLabels (G : SimpleGraph V) (O : Finset V) (D : ℕ) := PinEdge G O → Fin D × Fin D

def pinEnd (e : PinEdge G O) : V := if e.val.val.1 ∈ O then e.val.val.2 else e.val.val.1

def pinCut (G : SimpleGraph V) [DecidableRel G.Adj] (O A : Finset V) : Finset (PinEdge G O) :=
  Finset.univ.filter fun e ↦ ¬edgeTouches O e.val ∧
    ¬(e.val.val.1 ∈ A ↔ e.val.val.2 ∈ A)

def pinLabels (O : Finset V) (x : ReplicaLabels G D) : PinLabels G O D := fun e ↦ x e.val

def flipAt (A : Finset V) (v : V) (p : Fin D × Fin D) := if v ∈ A then p.swap else p

def pinPerm (O A : Finset V) : Equiv.Perm (PinLabels G O D) :=
  Equiv.piCongrRight fun e ↦ if pinEnd e ∈ A then Equiv.prodComm _ _ else Equiv.refl _

omit [Fintype V] [DecidableRel G.Adj] in
theorem pinPerm_apply (A : Finset V) (i : PinLabels G O D) (e : PinEdge G O) :
    pinPerm O A i e = flipAt A (pinEnd e) (i e) := by
  by_cases h : pinEnd e ∈ A <;>
    simp [pinPerm, flipAt, h]

omit [Fintype V] [DecidableRel G.Adj] in
theorem single_pin_iff (O A : Finset V) (e : PinEdge G O) (a b : Fin D × Fin D) :
    ((e.val.val.1 ∉ O → b = flipAt A e.val.val.1 a) ∧
     (e.val.val.2 ∉ O → b = flipAt A e.val.val.2 a)) ↔
      b = flipAt A (pinEnd e) a ∧
        ((¬edgeTouches O e.val ∧ ¬(e.val.val.1 ∈ A ↔ e.val.val.2 ∈ A)) → a.1 = a.2) := by
  have he := e.property
  by_cases hu : e.val.val.1 ∈ O
  · have hv : e.val.val.2 ∉ O := fun h ↦ he ⟨hu, h⟩
    simp [hu, hv, edgeTouches, pinEnd]
  by_cases hv : e.val.val.2 ∈ O
  · simp [hu, hv, edgeTouches, pinEnd]
  by_cases ha : e.val.val.1 ∈ A <;> by_cases hb : e.val.val.2 ∈ A <;>
    simp [ha, hb, hu, hv, edgeTouches, pinEnd, flipAt, Prod.ext_iff] <;> grind

theorem pin_constraints (O A : Finset V) (x y : ReplicaLabels G D) :
    (∀ v ∉ O, ∀ e : IncidentEdge G v, y e.val = flipAt A v (x e.val)) ↔
      pinLabels O y = pinPerm O A (pinLabels O x) ∧ agreesOn (pinCut G O A) (pinLabels O x) := by
  have h (e : PinEdge G O) := single_pin_iff O A e (x e.val) (y e.val)
  constructor
  · intro hf
    have H (e : PinEdge G O) := (h e).mp
      ⟨fun hv ↦ hf _ hv ⟨e.val, Or.inl rfl⟩, fun hv ↦ hf _ hv ⟨e.val, Or.inr rfl⟩⟩
    exact ⟨funext fun e ↦ (H e).1.trans (pinPerm_apply A (pinLabels O x) e).symm,
      fun e he ↦ (H e).2 (Finset.mem_filter.mp he).2⟩
  · rintro ⟨hp, hd⟩ v hv ⟨e, he⟩
    have hn : ¬edgeInside O e := by
      rcases he with he | he
      · exact fun h' ↦ hv (he ▸ h'.1)
      · exact fun h' ↦ hv (he ▸ h'.2)
    let p : PinEdge G O := ⟨e, hn⟩
    have H := (h p).mpr ⟨(congrFun hp p).trans (pinPerm_apply A _ p),
      fun hc ↦ hd p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩
    rcases he with rfl | rfl
    · exact H.1 hv
    · exact H.2 hv

theorem swapProfile_iff (A : Finset V) (v : V) (x y : ReplicaLabels G D) :
    swapProfile A v (replicaAtSite v x) (replicaAtSite v y) =
      if ∀ e : IncidentEdge G v, y e.val = flipAt A v (x e.val) then 1 else 0 := by
  by_cases hv : v ∈ A
  · simp only [swapProfile, Matrix.of_apply, hv, ite_true, Matrix.one_apply, flipAt]
    congr 1
    apply propext
    simp only [replicaAtSite, Prod.ext_iff, funext_iff, atSite, Prod.fst_swap,
      Prod.snd_swap, forall_and]
    constructor <;> intro h <;> exact ⟨fun e ↦ (h.2 e).symm, fun e ↦ (h.1 e).symm⟩
  · simp only [swapProfile, Matrix.of_apply, hv, ite_false, Matrix.one_apply, flipAt]
    congr 1
    apply propext
    simp only [replicaAtSite, Prod.ext_iff, funext_iff, atSite, forall_and]
    constructor <;> intro h <;> exact ⟨fun e ↦ (h.1 e).symm, fun e ↦ (h.2 e).symm⟩

end PEPSProofs.AmplitudeFinitePowers
