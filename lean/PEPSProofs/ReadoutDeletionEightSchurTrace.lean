import QICLean.Representation.WeylDimension

/-! The Schur sector trace for the two permutation sums that occur in
the Wishart overlap moments. -/

open Matrix PermutationRepresentation TensorPower

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The trace of the two Wick fixed-point sums in their tensor-power
representation is the sum of their sector eigenvalues weighted by
the total dimension of each sector. -/
theorem wishart_fixSum_product_trace (D a b k : ℕ) :
    (groupAlgebraRep (copyPerm (Fin D) k) (fixSum a k * fixSum b k)).trace =
      ∑ l : IrrepLabel (Equiv.Perm (Fin k)),
        fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l) := by
  let φ := copyPerm (Fin D) k
  let R := groupAlgebraRep φ
  let M := fixSum a k * fixSum b k
  have hSector (l : IrrepLabel (Equiv.Perm (Fin k))) :
      M * IrrepLabel.centralIdem l =
        (fixScalar a l * fixScalar b l) • IrrepLabel.centralIdem l := by
    unfold M
    rw [mul_assoc, fixSum_mul_centralIdem, mul_smul_comm, fixSum_mul_centralIdem,
      smul_smul, mul_comm (fixScalar b l)]
  calc
    _ = ∑ l : IrrepLabel (Equiv.Perm (Fin k)), (R M * labelProj φ l).trace := by
      rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_labelProj, mul_one]
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (R M * R (IrrepLabel.centralIdem l)).trace = _
      rw [← map_mul, hSector, map_smul, Matrix.trace_smul, smul_eq_mul]
      change fixScalar a l * fixScalar b l * (labelProj φ l).trace = _
      rw [trace_labelProj, Nat.cast_mul]

end PEPSProofs.ReadoutBorn
