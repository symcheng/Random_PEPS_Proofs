import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Equiv.Prod

/-! Configuration spaces for the tube cut in `app:separatortubes`.
Given the partitions of sites and bonds, these equivalences reindex all
assignments at once. Each boundary bond has just one shared label. -/

namespace PEPSProofs.SignedLocalProduct

variable {t : ℕ} {V K P U J B I D : Type}

/-- Physical labels split into exterior labels and one output per tube. -/
def vertexAssignments (D : Type) (eV : V ≃ K ⊕ (Fin t × P)) :
    (V → D) ≃ (K → D) × (Fin t → P → D) :=
  (eV.arrowCongr (Equiv.refl D)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _)

@[simp] theorem vertexAssignments_exterior (eV : V ≃ K ⊕ (Fin t × P)) (σ : V → D) (k : K) :
    (vertexAssignments D eV σ).1 k = σ (eV.symm (.inl k)) := by
  rfl

@[simp] theorem vertexAssignments_tube (eV : V ≃ K ⊕ (Fin t × P)) (σ : V → D)
    (i : Fin t) (p : P) :
    (vertexAssignments D eV σ).2 i p = σ (eV.symm (.inr (i, p))) := by
  rfl

/-- Put the shared boundary labels first, then the exterior internal
labels and finally the internal labels of each tube. -/
def bondAssignments (D : Type) (eU : U ≃ J ⊕ (Fin t × (B ⊕ I))) :
    (U → D) ≃ (Fin t → B → D) × (J → D) × (Fin t → I → D) :=
  let split := ((Equiv.refl (Fin t)).arrowCongr (Equiv.sumArrowEquivProdArrow B I D)).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ ↦ B → D) (fun _ ↦ I → D))
  (vertexAssignments D eU).trans <| (Equiv.prodCongr (.refl _) split).trans
    { toFun := fun (exterior, boundary, internal) ↦ (boundary, exterior, internal)
      invFun := fun (boundary, exterior, internal) ↦ (exterior, boundary, internal) }

@[simp] theorem bondAssignments_boundary (eU : U ≃ J ⊕ (Fin t × (B ⊕ I))) (τ : U → D)
    (i : Fin t) (b : B) :
    (bondAssignments D eU τ).1 i b = τ (eU.symm (.inr (i, .inl b))) := by
  rfl

@[simp] theorem bondAssignments_exterior (eU : U ≃ J ⊕ (Fin t × (B ⊕ I))) (τ : U → D)
    (j : J) :
    (bondAssignments D eU τ).2.1 j = τ (eU.symm (.inl j)) := by
  rfl

@[simp] theorem bondAssignments_internal (eU : U ≃ J ⊕ (Fin t × (B ⊕ I))) (τ : U → D)
    (i : Fin t) (q : I) :
    (bondAssignments D eU τ).2.2 i q = τ (eU.symm (.inr (i, .inr q))) := by
  rfl

/-- The horizontal and vertical assignments in TNLean's
`torusBondNetwork_one` indexed by site and a direction bit. -/
def pairedBonds (D V : Type) : ((V → D) × (V → D)) ≃ ((V × Bool) → D) :=
  (Equiv.arrowProdEquivProdArrow V (fun _ ↦ D) (fun _ ↦ D)).symm.trans <|
    ((Equiv.refl V).arrowCongr (Equiv.boolArrowEquivProd D).symm).trans
      (Equiv.curry V Bool D).symm

@[simp] theorem pairedBonds_false (τ : (V → D) × (V → D)) (v : V) :
    pairedBonds D V τ (v, false) = τ.1 v := by
  rfl

@[simp] theorem pairedBonds_true (τ : (V → D) × (V → D)) (v : V) :
    pairedBonds D V τ (v, true) = τ.2 v := by
  rfl

end PEPSProofs.SignedLocalProduct
