import PEPSProofs.CheckerboardWardFour
import QICLean.Representation.JucysRecursion

/-! Multiply by the permutation Gram matrix one copy at a time, using
the fixed-word recursion. Each stage uses only a diagonal term and the
transpositions with the last copy. -/

open Matrix PermutationRepresentation TensorPower
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {k : ℕ}

theorem cbWard_fixed_count (q : ℕ) (σ : Equiv.Perm (Fin k)) :
    fixCount q σ = q ^ cbWardCycles σ := by
  have ht := trace_permOp_inv (q := q) σ
  rw [groupAlgebraRep_single, one_smul, cbWard_cycle_trace, Fintype.card_fin,
    cbWard_cycles_inv, ← Nat.cast_pow] at ht
  exact_mod_cast ht.symm

variable {n : ℕ}

def cbWardPass (q : ℕ) (e : Fin (n + 1) → Fin k)
    (f : Equiv.Perm (Fin k) → ℤ) (π : Equiv.Perm (Fin k)) : ℤ :=
  q * f π + ∑ j : Fin n, f (π * Equiv.swap (e j.castSucc) (e (Fin.last n)))

def cbWardSweep (q : ℕ) : {m : ℕ} → (Fin m → Fin k) →
    (Equiv.Perm (Fin k) → ℤ) → (Equiv.Perm (Fin k) → ℤ)
  | 0, _, f => f
  | _m + 1, e, f => cbWardPass q e (cbWardSweep q (e ∘ Fin.castSucc) f)

theorem cbWard_convolve (q : ℕ) (f : Equiv.Perm (Fin k) → ℤ)
    (ι : Equiv.Perm (Fin n) →* Equiv.Perm (Fin k)) (e : Fin n → Fin k)
    (hι : ∀ i j, ι (Equiv.swap i j) = Equiv.swap (e i) (e j)) (π : Equiv.Perm (Fin k)) :
    (∑ σ : Equiv.Perm (Fin n), (fixCount q σ : ℤ) * f (π * ι σ)) = cbWardSweep q e f π := by
  induction n generalizing π with
  | zero =>
    have hq : fixCount q (1 : Equiv.Perm (Fin 0)) = 1 := by simp [fixCount]
    rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 0)) = 1 by exact Subsingleton.elim _ _,
      hq, Nat.cast_one, one_mul, map_one, mul_one]
    rfl
  | succ n ih =>
    let ι' := ι.comp (firstCopies n)
    have hh (i j : Fin n) : ι' (Equiv.swap i j) =
        Equiv.swap ((e ∘ Fin.castSucc) i) ((e ∘ Fin.castSucc) j) := by
      rw [MonoidHom.comp_apply, IrrepLabel.firstCopies_swap, hι]
      rfl
    let E := Equiv.ofBijective _ (decomp_bijective (m := n))
    rw [← E.sum_comp, Fintype.sum_prod_type, Fintype.sum_option, cbWardSweep, cbWardPass]
    have he p (σ : Equiv.Perm (Fin n)) : E (p, σ) = decomp p σ := rfl
    simp only [he]
    congr 1
    · simp only [fixCount_decomp_none, Nat.cast_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [decomp, Option.elim_none, one_mul]
      exact ih ι' _ hh π
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [fixCount_decomp_some]
      simp only [decomp, Option.elim_some, map_mul, hι, ← mul_assoc]
      exact ih ι' _ hh _

theorem cbWard_gram_sweep (q : ℕ) (f : Equiv.Perm (Fin k) → ℤ) (π : Equiv.Perm (Fin k)) :
    (∑ σ, f σ * (q : ℤ) ^ cbWardCount (π⁻¹ * σ)) = cbWardSweep q id f π := by
  rw [← cbWard_convolve q f (MonoidHom.id _) id (fun _ _ ↦ rfl) π,
    ← Equiv.sum_comp (Equiv.mulLeft π)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show Equiv.mulLeft π σ = π * σ from rfl, inv_mul_cancel_left, cbWard_fixed_count,
    cbWard_cycles_count, Nat.cast_pow, mul_comm]
  rfl

end PEPSProofs.ReadoutBorn
