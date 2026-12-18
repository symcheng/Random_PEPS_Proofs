import PEPSProofs.ReadoutDeletionEightPartitionList
import PEPSProofs.ReadoutDeletionEightWishartPartitions

/-! Compute Wishart overlap moments by the existing padded partition list.
The conversion works in arbitrary dimension. No dimension-specific
expansion of the Vandermonde product is needed. -/

open Finset TensorPower PermutationRepresentation MeasureTheory QICLean.ComplexGaussian
open PEPSProofs.ReadoutBorn.EightDimerCertificate (partitions vandermonde nodup_partitions
  ofFn_mem_partitions mem_partitions)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem vand_cast {d : ℕ} (s : Fin d → ℕ) (hs : Antitone s) :
    (vandermonde (List.ofFn s) : ℝ) = Partition.vand (fun i ↦ (s i : ℝ)) := by
  induction d with
  | zero => simp [Partition.vand, Partition.rowPairs, vandermonde]
  | succ d ih =>
    have ht : Antitone (fun i : Fin d ↦ s i.succ) := fun _ _ h ↦ hs (Nat.succ_le_succ h)
    rw [List.ofFn_succ, vandermonde, Nat.cast_mul, ih _ ht, ← List.ofFn_comp', List.prod_ofFn]
    simp [Partition.vand, Partition.rowPairs, Finset.prod_filter, Fintype.prod_prod_type,
      Fin.prod_univ_succ, Nat.cast_sub (hs (Fin.zero_le _))]

def weylDenom (d : ℕ) : ℕ := vandermonde (List.ofFn fun i : Fin d ↦ d - 1 - i.val)

theorem weyl_cast (d : ℕ) :
    (weylDenom d : ℝ) = ∏ ij ∈ Partition.rowPairs d, ((ij.2 : ℝ) - ij.1) := by
  rw [weylDenom, vand_cast _ (by intro i j h; exact Nat.sub_le_sub_left h _), Partition.vand]
  refine Finset.prod_congr rfl fun ij h ↦ ?_
  have hlt : ij.1.val < ij.2.val := (Finset.mem_filter.mp h).2
  rw [← Nat.cast_sub (by omega), ← Nat.cast_sub hlt.le]
  congr 1
  omega

def sector (a b k : ℕ) {d : ℕ} (p : Fin d → ℕ) : ℚ :=
  let s := List.ofFn (Partition.shiftedPart p)
  let v := vandermonde s
  let c := ∏ i : Fin d, (a - i.val).ascFactorial (p i) * (b - i.val).ascFactorial (p i)
  ((v * (k.factorial * v) * c : ℕ) : ℚ) /
    ((weylDenom d * (s.map Nat.factorial).prod : ℕ) : ℚ)

theorem sector_cast {d k : ℕ} (a b : ℕ) {p : Fin d → ℕ} (hp : p ∈ Partition.padded d k) :
    (sector a b k p : ℝ) = wishartPartitionWeight a b p := by
  obtain ⟨ho, hs⟩ := Partition.mem_padded.mp hp
  have h : Antitone (Partition.shiftedPart p) :=
    fun _ _ hij ↦ Nat.add_le_add (ho hij) (Nat.sub_le_sub_left hij _)
  unfold sector wishartPartitionWeight
  dsimp only
  rw [Partition.weylFormula_eq_vand, Partition.hookFormula_eq_vand, hs, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_natCast, ← List.ofFn_comp', List.prod_ofFn]
  simp only [Nat.cast_mul, Nat.cast_prod, vand_cast _ h, weyl_cast, Finset.prod_mul_distrib]
  ring

def fromList (d : ℕ) (xs : List ℕ) (i : Fin d) : ℕ := xs[i.val]?.getD 0

theorem fromList_ofFn {d : ℕ} (p : Fin d → ℕ) : fromList d (List.ofFn p) = p := by
  funext i
  simp [fromList, i.isLt]

def angularQ (d a b k : ℕ) : ℚ :=
  ((partitions d k k).map (fun xs ↦ sector a b k (fromList d xs))).sum /
    (((a * d).ascFactorial k * (b * d).ascFactorial k : ℕ) : ℚ)

theorem partition_sum (d a b k : ℕ) :
    (∑ p ∈ Partition.padded d k, wishartPartitionWeight a b p) =
      (((partitions d k k).map (fun xs ↦ sector a b k (fromList d xs))).sum : ℚ) := by
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ (nodup_partitions d k k)]
  refine Finset.sum_bij (fun p _ ↦ List.ofFn p) ?_ ?_ ?_ ?_
  · exact fun p hp ↦ List.mem_toFinset.mpr ((ofFn_mem_partitions p).mpr hp)
  · exact fun _ _ _ _ h ↦ List.ofFn_injective h
  · intro xs hx
    have hm := List.mem_toFinset.mp hx
    have hl := (mem_partitions.mp hm).1
    let p (i : Fin d) := xs.get (Fin.cast hl.symm i)
    have he : List.ofFn p = xs := (List.ofFn_congr hl xs.get).symm.trans (List.ofFn_get xs)
    exact ⟨p, (ofFn_mem_partitions p).mp (he.symm ▸ hm), he⟩
  · intro p hp
    simp only [Function.comp_apply, fromList_ofFn, sector_cast a b hp]

theorem angular_lintegral {d a b : ℕ} (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) (k : ℕ) :
    (∫⁻ z : Sample (Fin a × Fin d) × Sample (Fin b × Fin d),
        ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / d) ^ k)
      ∂(law (Fin a × Fin d)).prod (law (Fin b × Fin d))) =
      ENNReal.ofReal (angularQ d a b k : ℝ) := by
  rw [gaussianWishartAngular_padded_nat_lintegral hd ha hb, partition_sum, angularQ,
    Rat.cast_div, Rat.cast_natCast]

theorem angular_nonneg (d a b k : ℕ) : 0 ≤ (angularQ d a b k : ℝ) := by
  rw [angularQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_list_sum, List.map_map]
  refine div_nonneg (List.sum_nonneg fun t ht ↦ ?_) (by positivity)
  obtain ⟨xs, _, rfl⟩ := List.mem_map.mp ht
  simp only [Function.comp_apply, sector, Rat.cast_div, Rat.cast_natCast]
  positivity

end PEPSProofs.ReadoutBorn.CheckerboardNine
