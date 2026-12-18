import PEPSProofs.CheckerboardSevenBondPacked

/-! Accumulate the signed sectors from sixteen cached free numerators before taking absolute values. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "enc" => wickEightPermCode
attribute [local irreducible] wickEightPermCode wickEightPackedLengthLookup
  wickEightPackedDistanceLookupFromInverse freeAt packEnd maskAt

def submasks (i : Fin 16) : List (Fin 16) :=
  (List.finRange 16).filter fun j ↦ decide (maskAt j ⊆ maskAt i)

theorem sum_submasks (i : Fin 16) (f : Pattern → ℤ) :
    ((submasks i).map fun j ↦ f (maskAt j)).sum = ∑ P ∈ (maskAt i).powerset, f P := by
  rw [submasks, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  refine Finset.sum_equiv (Equiv.ofBijective maskAt maskAt_bijective) (fun j ↦ ?_) (fun _ _ ↦ rfl)
  simp [Equiv.ofBijective, Finset.mem_powerset]

def sectorTerms : Vector (List (Fin 16 × ℤ)) 16 :=
  Vector.ofFn fun i ↦ (submasks i).map fun j ↦ (j, (-1 : ℤ) ^ ((maskAt i).card - (maskAt j).card))

def sectorAt (values : Vector ℕ 16) (i : Fin 16) : ℤ :=
  (sectorTerms[i.val].map fun t ↦ t.2 * Int.ofNat values[t.1.val]).sum

theorem sectorAt_eq (x y : WickEightSpin) (i : Fin 16) :
    sectorAt (Vector.ofFn (freeAt (packEnd true (enc x)) (packEnd false (enc y)))) i =
      sectorNumerator x y (maskAt i) := by
  rw [sectorNumerator, ← sum_submasks]
  simp only [sectorAt, sectorTerms, Vector.getElem_ofFn, List.map_map, Function.comp_def, Fin.eta,
    freeAt_eq]
  rfl

def packedKernel (x y : PackedEnd) : ℕ :=
  let values := Vector.ofFn (freeAt x y)
  ((List.finRange 16).map fun i ↦ (sectorAt values i).natAbs).sum

theorem packedKernel_eq (x y : WickEightSpin) :
    packedKernel (packEnd true (enc x)) (packEnd false (enc y)) = kernelNumerator x y := by
  unfold packedKernel kernelNumerator
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  refine Fintype.sum_equiv (Equiv.ofBijective maskAt maskAt_bijective) _ _ (fun i ↦ ?_)
  exact congrArg Int.natAbs (sectorAt_eq x y i)

def packedMoment (x y : PackedEnd) : ℕ × ℕ :=
  let k := packedKernel x y
  (k, k ^ 2)

theorem packedMoment_eq (x y : WickEightSpin) :
    packedMoment (packEnd true (enc x)) (packEnd false (enc y)) =
      (kernelNumerator x y ^ 1, kernelNumerator x y ^ 2) := by
  simp only [packedMoment, packedKernel_eq, pow_one]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
