import PEPSProofs.SignedLocalProductBondGeometry
import PEPSProofs.SignedLocalProductLipschitz
import PEPSProofs.SignedLocalProductReference

/-! The unswept, single-layer matrix of one 5 by (2r+6) tube. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

variable {r : ℕ}

abbrev TubePhysical (r : ℕ) := TubePos r → Fin 2
abbrev TubeInput (r : ℕ) := TubeBoundaryBond r → Fin 2
abbrev TubeInternal (r : ℕ) := TubeInsideBond r → Fin 2
abbrev TubeArray (r : ℕ) := TubePos r → TubeIndex → ℂ

/-- The five local indices, in the same order as the native Gaussian rows. -/
def tubeIndex (p : TubePos r) (σ : TubePhysical r) (b : TubeInput r) (q : TubeInternal r) :
    TubeIndex :=
  let f := Sum.elim b q
  (σ p, f (tubeLeg p true true), f (tubeLeg p false true),
    f (tubeLeg p true false), f (tubeLeg p false false))

/-- Sum only over the internal bonds. Both the full boundary string and
the physical output stay free. -/
def rectangleMatrix (A : TubeArray r) : Matrix (TubePhysical r) (TubeInput r) ℂ :=
  localBlockMatrix (fun σ b q p ↦ tubeIndex p σ b q) A

def referenceArray (r : ℕ) (x y : Bool) : TubeArray r :=
  fun p ↦ referenceEntry r p.1 p.2 x y

theorem rectangleMatrix_apply (A : TubeArray r) (σ : TubePhysical r) (b : TubeInput r) :
    rectangleMatrix A σ b = ∑ q, ∏ p, A p (tubeIndex p σ b q) := by
  rfl

end

end PEPSProofs.SignedLocalProduct
