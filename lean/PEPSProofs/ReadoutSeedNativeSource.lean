import PEPSProofs.ReadoutSeedNativeRatio
import PEPSProofs.ReadoutSeedPathGaussians

/-! The unit Gram purification on the native cut in the ordered path
registers, with all exterior row information retained. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

namespace SeedGraphPath

abbrev ExteriorRows (P : SeedGraphPath (G := G)) (D : ℕ) :=
  (seedCut (G := G) P.sites).CutRows D 2

abbrev LeftExterior (P : SeedGraphPath (G := G)) (D : ℕ) :=
  SeedExteriorRegister P.sites (P.vertex 0) D

abbrev CenterExterior (P : SeedGraphPath (G := G)) (D : ℕ) :=
  SeedExteriorRegister P.sites (P.vertex 1) D

abbrev RightExterior (P : SeedGraphPath (G := G)) (D : ℕ) :=
  SeedExteriorRegister P.sites (P.vertex 2) D

def boundaryTriples (P : SeedGraphPath (G := G)) (D : ℕ) :
    ((seedCut (G := G) P.sites).BoundaryEdge → Fin D) ≃
      P.LeftExterior D × (P.CenterExterior D × P.RightExterior D) :=
  seedBoundaryTriples P.a P.b P.c (G.ne_of_adj P.ab) P.ac_ne (G.ne_of_adj P.bc) D

omit [DecidableRel G.Adj] in
theorem boundaryTriples_apply (P : SeedGraphPath (G := G))
    (b : (seedCut (G := G) P.sites).BoundaryEdge → Fin D) :
    P.boundaryTriples D b = (fun e ↦ b e.val, fun e ↦ b e.val, fun e ↦ b e.val) := rfl

def boundarySourceIndex (P : SeedGraphPath (G := G)) (D : ℕ) :
    (((seedCut (G := G) P.sites).BoundaryEdge → Fin D) × P.ExteriorRows D) ≃
      P.LeftExterior D × (P.CenterExterior D × (P.RightExterior D × P.ExteriorRows D)) :=
  ((P.boundaryTriples D).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)))

def boundarySource (P : SeedGraphPath (G := G)) (A : SiteRows G D 2) (U : Finset V) :
    EuclideanSpace ℂ (P.LeftExterior D × (P.CenterExterior D × (P.RightExterior D × P.ExteriorRows D))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (P.boundarySourceIndex D)
    (seedExteriorUnit (seedCut (G := G) P.sites) A U)

theorem boundarySource_norm (P : SeedGraphPath (G := G)) (A : SiteRows G D 2) (U : Finset V)
    (h : 0 < ((seedCut (G := G) P.sites).cutGram A U).trace.re) : ‖P.boundarySource A U‖ = 1 := by
  rw [boundarySource, LinearIsometryEquiv.norm_map, seedExteriorUnit_norm _ _ _ h]

theorem boundarySource_apply (P : SeedGraphPath (G := G)) (A : SiteRows G D 2) (U : Finset V)
    (b : (seedCut (G := G) P.sites).BoundaryEdge → Fin D) (s : P.ExteriorRows D) :
    P.boundarySource A U ((P.boundaryTriples D b).1, (P.boundaryTriples D b).2.1, (P.boundaryTriples D b).2.2, s) =
      seedExteriorUnit (seedCut (G := G) P.sites) A U (b, s) := by
  simp only [boundarySource, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  change seedExteriorUnit (seedCut (G := G) P.sites) A U ((P.boundarySourceIndex D).symm
    (P.boundarySourceIndex D (b, s))) = _
  rw [Equiv.symm_apply_apply]

end SeedGraphPath

end PEPSProofs.ReadoutBorn
