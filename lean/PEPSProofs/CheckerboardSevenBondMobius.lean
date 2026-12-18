import PEPSProofs.CheckerboardSevenBondSectors
import PEPSProofs.AmplitudeFinitePowersCorrection

/-! Exact indicators of the four marked pairs by Boolean inclusion-exclusion. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open AmplitudeFinitePowers
open scoped Classical

variable {D : ℕ} [NeZero D]

def freePairs (D : ℕ) [NeZero D] (x y : WickEightSpin) (J : Pattern) :=
  ∑ b : Block (D ^ 2) with flags b ⊆ J, edgeSpin (packed b) x y

theorem freePairs_eq (x y : WickEightSpin) (J : Pattern) :
    freePairs D x y J = ∑ I ∈ J.powerset, sector D x y I := by
  unfold sector freePairs
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp only [Finset.mem_powerset]

theorem sector_mobius (x y : WickEightSpin) (I : Pattern) :
    sector D x y I =
      ∑ J ∈ I.powerset, (-1 : ℂ) ^ (I.card - J.card) * freePairs D x y J := by
  have hs (n : ℕ) : (-1 : ℂ) ^ n = ↑((-1 : ℝ) ^ n) := by simp
  have hr := patchCoeff_eq_of_expansion (fun J ↦ (freePairs D x y J).re)
    (fun J ↦ (sector D x y J).re) I (fun J _ ↦ by rw [freePairs_eq, Complex.re_sum])
  have hi := patchCoeff_eq_of_expansion (fun J ↦ (freePairs D x y J).im)
    (fun J ↦ (sector D x y J).im) I (fun J _ ↦ by rw [freePairs_eq, Complex.im_sum])
  apply Complex.ext
  · simpa only [patchCoeff, Complex.re_sum, hs, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hr.symm
  simpa only [patchCoeff, Complex.im_sum, hs, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] using hi.symm

theorem kernel_mobius (x y : WickEightSpin) :
    kernel D x y = ∑ I : Pattern,
      ‖∑ J ∈ I.powerset, (-1 : ℂ) ^ (I.card - J.card) * freePairs D x y J‖ := by
  unfold kernel
  exact Finset.sum_congr rfl fun I _ ↦ congrArg norm (sector_mobius x y I)

theorem packed_slot {K : ℕ} (b : Block K) (k : Fin 4) (j : Fin 2) :
    packed b (wickEightReplicaIndex k j) = if j = 0 then (b k).1 else (b k).2 := by
  fin_cases k <;> fin_cases j <;> rfl

theorem packed_bijective (K : ℕ) : Function.Bijective (packed (K := K)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro b c he
    funext k
    have h (j : Fin 2) := congrFun he (wickEightReplicaIndex k j)
    apply Prod.ext
    · simpa only [packed_slot, ite_true] using h 0
    simpa only [packed_slot, Fin.isValue, Fin.reduceEq, ite_false] using h 1
  simp only [Block, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]

theorem packed_zero {K : ℕ} [NeZero K] : packed (0 : Block K) = 0 := by
  funext j
  fin_cases j <;> rfl

theorem flags_empty {K : ℕ} [NeZero K] (b : Block K) : flags b = ∅ ↔ b = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [flags, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not, funext_iff,
    Pi.zero_apply]
  rfl

theorem free_empty (x y : WickEightSpin) :
    freePairs D x y ∅ = edgeSpin (D := D) 0 x y := by
  have he := flags_empty (K := D ^ 2)
  simp only [freePairs, Finset.subset_empty, he, Finset.filter_eq', Finset.mem_univ,
    ite_true, Finset.sum_singleton, packed_zero]

theorem free_full (x y : WickEightSpin) :
    freePairs D x y Finset.univ = ∑ i : Fin 8 → Fin (D ^ 2), edgeSpin i x y := by
  simp only [freePairs, Finset.subset_univ, Finset.filter_true]
  exact Equiv.sum_comp (Equiv.ofBijective packed (packed_bijective _)) (fun i ↦ edgeSpin i x y)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
