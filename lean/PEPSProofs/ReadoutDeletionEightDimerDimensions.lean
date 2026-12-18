import PEPSProofs.ReadoutDeletionEightPartitionList
import PEPSProofs.ReadoutDeletionEightWishartPartitions

/-! The integer Vandermonde, hook, and content arithmetic used by the
six-dimensional dimer certificate. -/

open Finset TensorPower PermutationRepresentation MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

private theorem rising_eq_ascFactorial (p n : ℕ) : rising p n = p.ascFactorial n := by
  rw [rising, Nat.ascFactorial_eq_prod_range, ← List.toFinset_range,
    List.prod_toFinset (fun i ↦ p + i) List.nodup_range]

private theorem six_denom :
    (∏ ij ∈ Partition.rowPairs 6, ((ij.2 : ℝ) - ij.1)) = 34560 := by
  norm_num [Partition.rowPairs, Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_succ]

private theorem six_vandermonde (s : Fin 6 → ℕ) (hs : Antitone s) :
    (vandermonde (List.ofFn s) : ℝ) = Partition.vand (fun i ↦ (s i : ℝ)) := by
  rw [show List.ofFn s = [s 0, s 1, s 2, s 3, s 4, s 5] by rfl]
  have h (i j : Fin 6) (hij : i ≤ j) : ((s i - s j : ℕ) : ℝ) = (s i : ℝ) - s j :=
    Nat.cast_sub (hs hij)
  norm_num [vandermonde, Partition.vand, Partition.rowPairs, Finset.prod_filter, Fintype.prod_prod_type,
    Fin.prod_univ_succ, List.map_cons, List.prod_cons, h]

private theorem cast_div_eq_of_integral {n d z : ℕ} (hd : 0 < d)
    (h : (z : ℝ) = (n : ℝ) / d) :
    ((n / d : ℕ) : ℝ) = (n : ℝ) / d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : z * d = n := by exact_mod_cast (eq_div_iff hd').mp h
  have he : n / d = z := by rw [← hn, Nat.mul_div_cancel _ hd]
  rwa [he]

/-- The executable integer weight agrees with the Weyl, hook, and
content product on every padded partition of a six-dimensional sector. -/
theorem dimensionProduct_eq_partitionWeight (a b k : ℕ) {p : Fin 6 → ℕ}
    (hp : p ∈ Partition.padded 6 k) :
    (dimensionProduct a b k (List.ofFn p) : ℝ) = wishartPartitionWeight a b p := by
  obtain ⟨hpOrd, hpSum⟩ := Partition.mem_padded.mp hp
  obtain ⟨l, hl, hlp⟩ := exists_part_eq hpOrd hpSum
  let s := Partition.shiftedPart p
  have hs : Antitone s := by
    intro i j hij
    have h := hpOrd hij
    have hi : (i : ℕ) ≤ j := hij
    dsimp [s, Partition.shiftedPart]
    omega
  let v := vandermonde (List.ofFn s)
  let d := ((List.ofFn s).map Nat.factorial).prod
  have hv : (v : ℝ) = Partition.vand (fun i ↦ (s i : ℝ)) := six_vandermonde s hs
  have hd : d = ∏ i, (s i).factorial := by
    rw [show d = (List.ofFn fun i ↦ (s i).factorial).prod by rfl, List.prod_ofFn]
  have hdPos : 0 < d := by
    rw [hd]
    exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  have hUnitary : (multiplicity (copyPerm (Fin 6) k) l : ℝ) = (v : ℝ) / 34560 := by
    rw [multiplicity_eq_weylFormula l hl, hlp, Partition.weylFormula_eq_vand, six_denom, hv]
  have hSymmetric : (l.dim : ℝ) = ((k.factorial * v : ℕ) : ℝ) / d := by
    rw [dim_eq_hookFormula_of_rows l hl, hlp, Partition.hookFormula_eq_vand, hpSum,
      hd, Nat.cast_prod, Nat.cast_mul, hv]
  have hIndex : (List.ofFn p).zipIdx.map (fun x ↦ x.1 + 5 - x.2) = List.ofFn s := by
    rfl
  have hContents : (List.ofFn p).zipIdx.map (fun x ↦ rising (a - x.2) x.1 * rising (b - x.2) x.1) =
      List.ofFn (fun i : Fin 6 ↦ rising (a - i.val) (p i) * rising (b - i.val) (p i)) := by
    rfl
  unfold dimensionProduct
  rw [hIndex, hContents]
  change ((v / 34560 * ((k.factorial * v) / d) *
    (List.ofFn fun i : Fin 6 ↦ rising (a - i.val) (p i) * rising (b - i.val) (p i)).prod : ℕ) : ℝ) = _
  rw [List.prod_ofFn]
  simp_rw [rising_eq_ascFactorial, Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_prod]
  rw [cast_div_eq_of_integral (by norm_num : 0 < (34560 : ℕ)) hUnitary,
    cast_div_eq_of_integral hdPos hSymmetric]
  unfold wishartPartitionWeight
  rw [Nat.cast_ofNat, ← hUnitary, ← hSymmetric, multiplicity_eq_weylFormula l hl,
    dim_eq_hookFormula_of_rows l hl, hlp, mul_assoc _ (∏ i : Fin 6, ((a - i.val).ascFactorial (p i) : ℝ))]

private theorem wishart_partition_sum_eq_list (a b k : ℕ) :
    (∑ p ∈ Partition.padded 6 k, wishartPartitionWeight a b p) =
    ((partitions 6 k k).map (dimensionProduct a b k)).sum := by
  rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ (nodup_partitions 6 k k)]
  refine Finset.sum_bij (fun p _ ↦ List.ofFn p) ?_ ?_ ?_ ?_
  · intro p hp
    exact List.mem_toFinset.mpr ((ofFn_mem_partitions p).mpr hp)
  · intro p _ q _ hpq
    exact List.ofFn_injective hpq
  · intro xs hx
    have hx' := List.mem_toFinset.mp hx
    have hlen := (mem_partitions.mp hx').1
    let p (i : Fin 6) := xs.get (Fin.cast hlen.symm i)
    have hP : List.ofFn p = xs := (List.ofFn_congr hlen xs.get).symm.trans (List.ofFn_get xs)
    refine ⟨p, (ofFn_mem_partitions p).mp (hP.symm ▸ hx'), hP⟩
  · intro p hp
    exact (dimensionProduct_eq_partitionWeight a b k hp).symm

/-- The finite rational certificate evaluates the actual angular
moments of the two Gaussian Wishart matrices, at every integer order. -/
theorem angularMoment_eq_lintegral {a b : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) (k : ℕ) :
    (∫⁻ z : Sample (Fin a × Fin 6) × Sample (Fin b × Fin 6),
        ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / 6) ^ k)
      ∂(law (Fin a × Fin 6)).prod (law (Fin b × Fin 6))) =
        ENNReal.ofReal (angularMoment a b k : ℝ) := by
  have hMoment := gaussianWishartAngular_padded_nat_lintegral (by norm_num : 0 < (6 : ℕ)) ha hb k
  simp only [Nat.cast_ofNat] at hMoment
  rw [hMoment, wishart_partition_sum_eq_list, angularMoment]
  simp only [rising_eq_ascFactorial, Rat.cast_div, Rat.cast_natCast, Nat.mul_comm 6]

end PEPSProofs.ReadoutBorn.EightDimerCertificate
