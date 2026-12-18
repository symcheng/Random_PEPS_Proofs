import PEPSProofs.BiasConstantWickMatching

/-! The four-replica expansion at a hole in `bias:prop:partialsix`.
Each of the pairs (0,1) and (2,3) chooses one active copy. The other
copy supplies deterministic mean entries on both the ket and bra. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.BiasConstant

private def unusedReplica (p : PartialPairing (Fin 4)) (i : Fin 4) : ℂ :=
  if i ∈ used p then 0 else 1

/-- Each difference tests which copy can be inactive. If both choices
are possible in a pair, their contributions cancel. -/
def holeSign (p : PartialPairing (Fin 4)) : ℂ :=
  (unusedReplica p 1 - unusedReplica p 0) * (unusedReplica p 3 - unusedReplica p 2)

theorem norm_holeSign_le_one (p : PartialPairing (Fin 4)) : ‖holeSign p‖ ≤ 1 := by
  have h (i j : Fin 4) : ‖unusedReplica p i - unusedReplica p j‖ ≤ 1 := by
    unfold unusedReplica
    split_ifs <;> simp
  rw [holeSign, norm_mul]
  simpa only [one_mul] using mul_le_mul (h 1 0) (h 3 2) (norm_nonneg _) zero_le_one

variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]

def holeGram (r : ℂ) (a b : Fin 4 → I) (x : Sample I) : ℂ :=
  (replicaGram r {0, 2} a b x - replicaGram r {0, 3} a b x) -
    (replicaGram r {1, 2} a b x - replicaGram r {1, 3} a b x)

theorem holeGram_integrable (r : ℂ) (a b : Fin 4 → I) :
    Integrable (holeGram r a b) (law I) := by
  have h (U : Finset (Fin 4)) := replicaGram_integrable r U a b
  exact ((h {0, 2}).sub (h {0, 3})).sub ((h {1, 2}).sub (h {1, 3}))

omit [Fintype I] in
private theorem contribution_at_hole (t : ℂ) (a b : Fin 4 → I) (p : PartialPairing (Fin 4))
    (U : Finset (Fin 4)) (i j : Fin 4) (hU : U = ({i, j} : Finset (Fin 4))ᶜ) :
    partialContribution t U a b p =
      unusedReplica p i * unusedReplica p j * partialContribution t Finset.univ a b p := by
  rw [hU]
  simp only [partialContribution, Finset.subset_compl_comm, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_compl, Finset.subset_univ, true_and, unusedReplica]
  by_cases hi : i ∈ used p <;> by_cases hj : j ∈ used p <;> simp [hi, hj]

/-- The local Wick moment at a shared hole, with all partial pairings
summed once and the four choices of active copies absorbed into the sign. -/
theorem holeGram_moment (r : ℂ) (a b : Fin 4 → I) :
    (∫ x, holeGram r a b x ∂law I) =
      ∑ p : PartialPairing (Fin 4),
        holeSign p * partialContribution (r * conj r) Finset.univ a b p := by
  have h (U : Finset (Fin 4)) := replicaGram_integrable r U a b
  have hsub := integral_sub ((h {0, 2}).sub (h {0, 3})) ((h {1, 2}).sub (h {1, 3}))
  simp only [Pi.sub_apply] at hsub
  unfold holeGram
  rw [hsub, integral_sub (h {0, 2}) (h {0, 3}), integral_sub (h {1, 2}) (h {1, 3})]
  simp only [replicaGram_moment, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc := contribution_at_hole (r * conj r) a b p
  rw [hc {0, 2} 1 3 (by decide), hc {0, 3} 1 2 (by decide),
    hc {1, 2} 0 3 (by decide), hc {1, 3} 0 2 (by decide)]
  rw [holeSign, sub_mul, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul]

end PEPSProofs.BiasConstant
