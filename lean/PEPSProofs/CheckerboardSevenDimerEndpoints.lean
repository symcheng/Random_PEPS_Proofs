import PEPSProofs.CheckerboardSevenGaussianMoments
import PEPSProofs.ReadoutDeletionEightPartitionList
import PEPSProofs.ReadoutDeletionEightWishartPartitions
import PEPSProofs.ReadoutDeletionEightAngularRegularity
import PEPSProofs.ReadoutDeletionEightDimerRounding
import QICLean.Analysis.TraceMulBound
import QICLean.Analysis.MatrixTraceInequalities
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The original product Gaussian law satisfies six of the no-gift
dimer endpoints in the dimension-seven routing certificate. The angular
bound uses the Schur moments and an inverse-power Taylor remainder. -/

open Finset TensorPower PermutationRepresentation MeasureTheory QICLean.ComplexGaussian
open PEPSProofs.ReadoutBorn.EightDimerCertificate (rising falling sqrtUpper partitions vandermonde nodup_partitions ofFn_mem_partitions mem_partitions)
open scoped BigOperators ENNReal ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenDimerCertificate

private def dimensionProduct (a b n : ℕ) (part : List ℕ) : ℕ :=
  let shifts := part.zipIdx.map fun (l, i) ↦ l + 6 - i
  let vand := vandermonde shifts
  let unitary := vand / 24883200
  let symmetric := (n.factorial * vand) / (shifts.map Nat.factorial).prod
  let contents := part.zipIdx.map fun (l, i) ↦ rising (a - i) l * rising (b - i) l
  unitary * symmetric * contents.prod

/-- The rational moment of the normalized overlap divided by the
virtual dimension, evaluated by the padded Schur partitions. -/
def angularMoment (a b k : ℕ) : ℚ :=
  (((partitions 7 k k).map (dimensionProduct a b k)).sum : ℚ) /
    ((rising (7 * a) k * rising (7 * b) k : ℕ) : ℚ)

private theorem rising_eq_ascFactorial (p n : ℕ) : rising p n = p.ascFactorial n := by
  rw [rising, Nat.ascFactorial_eq_prod_range, ← List.toFinset_range,
    List.prod_toFinset (fun i ↦ p + i) List.nodup_range]

private theorem seven_denom :
    (∏ ij ∈ Partition.rowPairs 7, ((ij.2 : ℝ) - ij.1)) = 24883200 := by
  norm_num [Partition.rowPairs, Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_succ]

private theorem seven_vandermonde (s : Fin 7 → ℕ) (hs : Antitone s) :
    (vandermonde (List.ofFn s) : ℝ) = Partition.vand (fun i ↦ (s i : ℝ)) := by
  rw [show List.ofFn s = [s 0, s 1, s 2, s 3, s 4, s 5, s 6] by rfl]
  have h (i j : Fin 7) (hij : i ≤ j) : ((s i - s j : ℕ) : ℝ) = (s i : ℝ) - s j :=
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
content product on every padded partition of a seven-dimensional sector. -/
theorem dimensionProduct_eq_partitionWeight (a b k : ℕ) {p : Fin 7 → ℕ}
    (hp : p ∈ Partition.padded 7 k) :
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
  have hv : (v : ℝ) = Partition.vand (fun i ↦ (s i : ℝ)) := seven_vandermonde s hs
  have hd : d = ∏ i, (s i).factorial := by
    rw [show d = (List.ofFn fun i ↦ (s i).factorial).prod by rfl, List.prod_ofFn]
  have hdPos : 0 < d := by
    rw [hd]
    exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  have hUnitary : (multiplicity (copyPerm (Fin 7) k) l : ℝ) = (v : ℝ) / 24883200 := by
    rw [multiplicity_eq_weylFormula l hl, hlp, Partition.weylFormula_eq_vand, seven_denom, hv]
  have hSymmetric : (l.dim : ℝ) = ((k.factorial * v : ℕ) : ℝ) / d := by
    rw [dim_eq_hookFormula_of_rows l hl, hlp, Partition.hookFormula_eq_vand, hpSum,
      hd, Nat.cast_prod, Nat.cast_mul, hv]
  have hIndex : (List.ofFn p).zipIdx.map (fun x ↦ x.1 + 6 - x.2) = List.ofFn s := by
    rfl
  have hContents : (List.ofFn p).zipIdx.map (fun x ↦ rising (a - x.2) x.1 * rising (b - x.2) x.1) =
      List.ofFn (fun i : Fin 7 ↦ rising (a - i.val) (p i) * rising (b - i.val) (p i)) := by
    rfl
  unfold dimensionProduct
  rw [hIndex, hContents]
  change ((v / 24883200 * ((k.factorial * v) / d) *
    (List.ofFn fun i : Fin 7 ↦ rising (a - i.val) (p i) * rising (b - i.val) (p i)).prod : ℕ) : ℝ) = _
  rw [List.prod_ofFn]
  simp_rw [rising_eq_ascFactorial, Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_prod]
  rw [cast_div_eq_of_integral (by norm_num : 0 < (24883200 : ℕ)) hUnitary,
    cast_div_eq_of_integral hdPos hSymmetric]
  unfold wishartPartitionWeight
  rw [Nat.cast_ofNat, ← hUnitary, ← hSymmetric, multiplicity_eq_weylFormula l hl,
    dim_eq_hookFormula_of_rows l hl, hlp, mul_assoc _ (∏ i : Fin 7, ((a - i.val).ascFactorial (p i) : ℝ))]

private theorem wishart_partition_sum_eq_list (a b k : ℕ) :
    (∑ p ∈ Partition.padded 7 k, wishartPartitionWeight a b p) =
    ((partitions 7 k k).map (dimensionProduct a b k)).sum := by
  rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ (nodup_partitions 7 k k)]
  refine Finset.sum_bij (fun p _ ↦ List.ofFn p) ?_ ?_ ?_ ?_
  · intro p hp
    exact List.mem_toFinset.mpr ((ofFn_mem_partitions p).mpr hp)
  · intro p _ q _ hpq
    exact List.ofFn_injective hpq
  · intro xs hx
    have hx' := List.mem_toFinset.mp hx
    have hlen := (mem_partitions.mp hx').1
    let p (i : Fin 7) := xs.get (Fin.cast hlen.symm i)
    have hP : List.ofFn p = xs := (List.ofFn_congr hlen xs.get).symm.trans (List.ofFn_get xs)
    refine ⟨p, (ofFn_mem_partitions p).mp (hP.symm ▸ hx'), hP⟩
  · intro p hp
    exact (dimensionProduct_eq_partitionWeight a b k hp).symm

/-- The finite rational certificate evaluates the actual angular
moments of the two Gaussian Wishart matrices, at every integer order. -/
theorem angularMoment_eq_lintegral {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (k : ℕ) :
    (∫⁻ z : Sample (Fin a × Fin 7) × Sample (Fin b × Fin 7),
        ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / 7) ^ k)
      ∂(law (Fin a × Fin 7)).prod (law (Fin b × Fin 7))) =
        ENNReal.ofReal (angularMoment a b k : ℝ) := by
  have hMoment := gaussianWishartAngular_padded_nat_lintegral (by norm_num : 0 < (7 : ℕ)) ha hb k
  simp only [Nat.cast_ofNat] at hMoment
  rw [hMoment, wishart_partition_sum_eq_list, angularMoment]
  simp only [rising_eq_ascFactorial, Rat.cast_div, Rat.cast_natCast, Nat.mul_comm 7]


abbrev DimerSample (a b : ℕ) := Sample (Fin a × Fin 7) × Sample (Fin b × Fin 7)

abbrev dimerLaw (a b : ℕ) : Measure (DimerSample a b) :=
  (law (Fin a × Fin 7)).prod (law (Fin b × Fin 7))

def dimerAngle {a b : ℕ} (z : DimerSample a b) : ℝ :=
  gaussianWishartAngular z.1 z.2

theorem angle_ae_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z ∂dimerLaw a b, 0 < dimerAngle z :=
  gaussianWishartAngular_ae_pos ha hb

theorem angle_measurable {a b : ℕ} : Measurable (dimerAngle (a := a) (b := b)) :=
  measurable_gaussianWishartAngular

theorem dimerAngle_positive_integral {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (k : ℕ) :
    Integrable (fun z : DimerSample a b ↦ (dimerAngle z / 7) ^ k) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (dimerAngle z / 7) ^ k ∂dimerLaw a b) = (angularMoment a b k : ℝ) := by
  let f (z : DimerSample a b) := (dimerAngle z / 7) ^ k
  have hfm : Measurable f := (angle_measurable.div_const _).pow_const _
  have hNN : 0 ≤ᵐ[dimerLaw a b] f := (angle_ae_pos (by omega) (by omega)).mono fun z hz ↦
    pow_nonneg (div_nonneg hz.le (by norm_num)) _
  have h := angularMoment_eq_lintegral ha hb k
  change (∫⁻ z, ENNReal.ofReal (f z) ∂dimerLaw a b) = _ at h
  have hInt : Integrable f (dimerLaw a b) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hfm.aestronglyMeasurable, h]
  exact ENNReal.toReal_ofReal (by unfold angularMoment; positivity)

private def centeredMoment (a b k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun j ↦ (Nat.choose k j : ℚ) * (-7 : ℚ) ^ j * angularMoment a b j).sum

private theorem center_expand (x : ℝ) (k : ℕ) :
    (1 - x) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (-7 : ℝ) ^ j * (x / 7) ^ j := by
  rw [show 1 - x = (-7 : ℝ) * (x / 7) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_pow, one_pow, mul_one]
  ring

/-- Exact moments of the centered original dimer angle, from the
rational partition sum followed by the binomial shift. -/
theorem centeredMoment_eq_integral {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (k : ℕ) :
    Integrable (fun z : DimerSample a b ↦ (1 - dimerAngle z) ^ k) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (1 - dimerAngle z) ^ k ∂dimerLaw a b) = (centeredMoment a b k : ℝ) := by
  let f (j : ℕ) (z : DimerSample a b) :=
    (Nat.choose k j : ℝ) * (-7 : ℝ) ^ j * (dimerAngle z / 7) ^ j
  have hInt (j : ℕ) : Integrable (f j) (dimerLaw a b) :=
    (dimerAngle_positive_integral ha hb j).1.const_mul _
  have hEq (j : ℕ) : (∫ z, f j z ∂dimerLaw a b) =
      (Nat.choose k j : ℝ) * (-7 : ℝ) ^ j * angularMoment a b j := by
    unfold f
    rw [integral_const_mul, (dimerAngle_positive_integral ha hb j).2]
  simp_rw [center_expand]
  change Integrable (fun z ↦ ∑ j ∈ Finset.range (k + 1), f j z) (dimerLaw a b) ∧ _
  refine ⟨integrable_finsetSum _ fun j _ ↦ hInt j, ?_⟩
  change (∫ z, ∑ j ∈ Finset.range (k + 1), f j z ∂dimerLaw a b) = _
  rw [integral_finsetSum _ (fun j _ ↦ hInt j)]
  simp_rw [hEq]
  unfold centeredMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat]

def inverseTaylorCoeff (s : ℚ) (k : ℕ) : ℚ :=
  ((List.range k).map fun j ↦ (s + j) / (j + 1)).prod

private def inverseTaylor (s : ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 6, (inverseTaylorCoeff s j : ℝ) * (1 - x) ^ j

theorem iterated_rpow (s x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ s) x =
      (∏ j ∈ Finset.range k, (s - j)) * x ^ (s - (k : ℝ)) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, descPochhammer_eval_eq_prod_range]

theorem cubeRoot_le {x : ℝ} (hx : 0 < x) (h7 : x ≤ 7) : x ^ (1 / 3 : ℝ) ≤ 1913 / 1000 := by
  by_contra! h
  have h3 := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1913 / 1000) (by decide : 3 ≠ 0)
  have hPow : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [hPow] at h3
  norm_num at h3
  linarith

private def taylorComparison (x : ℝ) : ℝ :=
  (1913 / 1000 : ℝ) * x ^ (-(3 : ℝ)) - x ^ (-(8 / 3 : ℝ))

private theorem taylorComparison_contDiffAt {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ContDiffAt ℝ k taylorComparison x :=
  (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).sub
    (Real.contDiffAt_rpow_const_of_ne hx.ne')

private theorem iterated_taylorComparison {x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k taylorComparison x =
      (1913 / 1000 : ℝ) * ((∏ j ∈ Finset.range k, (-(3 : ℝ) - j)) * x ^ (-(3 : ℝ) - (k : ℝ))) -
        ((∏ j ∈ Finset.range k, (-(8 / 3 : ℝ) - j)) * x ^ (-(8 / 3 : ℝ) - (k : ℝ))) := by
  have h3 : ContDiffAt ℝ ↑k (fun t : ℝ ↦ t ^ (-(3 : ℝ))) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hq : ContDiffAt ℝ ↑k (fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  change iteratedDeriv k ((fun t : ℝ ↦ (1913 / 1000 : ℝ) * t ^ (-(3 : ℝ))) -
    fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) x = _
  rw [iteratedDeriv_sub (contDiffAt_const.mul h3) hq, iteratedDeriv_const_mul _ h3,
    iterated_rpow, iterated_rpow]

private theorem iterated_six_taylorComparison_nonneg {x : ℝ} (hx : 0 < x) (h7 : x ≤ 7) :
    0 ≤ iteratedDeriv 6 taylorComparison x := by
  rw [iterated_taylorComparison hx]
  have hpow : x ^ (-(8 / 3 : ℝ) - (6 : ℕ)) = x ^ (-(3 : ℝ) - (6 : ℕ)) * x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  rw [hpow]
  norm_num only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_ofNat, Nat.cast_zero]
  have hp : 0 ≤ x ^ (-(3 : ℝ) - (6 : ℕ)) := by positivity
  have hc := mul_le_mul_of_nonneg_left (cubeRoot_le hx h7) hp
  have hb : 0 ≤ x ^ (-(3 : ℝ) - (6 : ℕ)) * x ^ (1 / 3 : ℝ) := by positivity
  linarith

private theorem taylorComparison_polynomial {x : ℝ} (hx : x ≠ 1) :
    taylorWithinEval taylorComparison 5 (Set.uIcc 1 x) 1 x =
      (1913 / 1000 : ℝ) * inverseTaylor 3 x - inverseTaylor (8 / 3) x := by
  have hUD : UniqueDiffOn ℝ (Set.uIcc 1 x) := by
    rcases lt_or_gt_of_ne hx with h | h
    · simpa only [Set.uIcc_of_ge h.le] using uniqueDiffOn_Icc h
    · simpa only [Set.uIcc_of_le h.le] using uniqueDiffOn_Icc h
  have hCenter : (1 : ℝ) ∈ Set.uIcc 1 x := Set.left_mem_uIcc
  have hDeriv (k : ℕ) : iteratedDerivWithin k taylorComparison (Set.uIcc 1 x) 1 =
      (1913 / 1000 : ℝ) * (∏ j ∈ Finset.range k, (-(3 : ℝ) - j)) -
        (∏ j ∈ Finset.range k, (-(8 / 3 : ℝ) - j)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD (taylorComparison_contDiffAt zero_lt_one k) hCenter,
      iterated_taylorComparison zero_lt_one]
    simp
  rw [taylor_within_apply]
  simp_rw [hDeriv, smul_eq_mul]
  unfold inverseTaylor
  norm_num [inverseTaylorCoeff, Finset.sum_range_succ, Finset.prod_range_succ, List.range,
    List.range.loop, Nat.factorial]
  ring

private theorem inverse_cube_remainder {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ)) - inverseTaylor 3 x =
      (1 - x) ^ 6 * ((x ^ 3)⁻¹ + 6 * (x ^ 2)⁻¹ + 21 * x⁻¹) := by
  rw [Real.rpow_neg hx.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num [inverseTaylor, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  field_simp [hx.ne']
  ring

/-- A degree-five Taylor polynomial controls the inverse power of the
angular overlap. Comparing the sixth derivatives gives a one-sided
remainder with the three exact inverse-cube coefficients. -/
theorem inverse_eightThird_le_taylor {x : ℝ} (hx : 0 < x) (h7 : x ≤ 7) :
    x ^ (-(8 / 3 : ℝ)) ≤ inverseTaylor (8 / 3) x +
      (1913 / 1000 : ℝ) * ((1 - x) ^ 6 * ((x ^ 3)⁻¹ + 6 * (x ^ 2)⁻¹ + 21 * x⁻¹)) := by
  by_cases h : x = 1
  · subst x
    norm_num [inverseTaylor, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  have hSubset : Set.uIcc 1 x ⊆ Set.Icc (min 1 x) (7 : ℝ) :=
    Set.uIcc_subset_Icc ⟨min_le_left _ _, by norm_num⟩ ⟨min_le_right _ _, h7⟩
  have hSmooth : ContDiffOn ℝ (↑(5 : ℕ) + 1) taylorComparison (Set.uIcc 1 x) := by
    intro t ht
    have ht' : 0 < t := (lt_min zero_lt_one hx).trans_le (hSubset ht).1
    exact (taylorComparison_contDiffAt ht' 6).contDiffWithinAt
  obtain ⟨t, ht, hRest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm h) hSmooth
  have htClosed : t ∈ Set.uIcc 1 x := ⟨ht.1.le, ht.2.le⟩
  have ht' : 0 < t := (lt_min zero_lt_one hx).trans_le (hSubset htClosed).1
  have hDeriv := iterated_six_taylorComparison_nonneg ht' (hSubset htClosed).2
  have hNN : 0 ≤ taylorComparison x - taylorWithinEval taylorComparison 5 (Set.uIcc 1 x) 1 x := by
    rw [hRest]
    change 0 ≤ iteratedDeriv 6 taylorComparison t * (x - 1) ^ (6 : ℕ) / _
    exact div_nonneg (mul_nonneg hDeriv (by positivity)) (by positivity)
  rw [taylorComparison_polynomial h] at hNN
  unfold taylorComparison at hNN
  rw [← inverse_cube_remainder hx]
  linarith


theorem angle_le_seven {a b : ℕ} (z : DimerSample a b) : dimerAngle z ≤ 7 := by
  let τ := normalizedGaussianWishart z.1
  let B := gaussianProbeMatrix z.2
  have hZ := gaussianProbeMatrix_posSemidef z.1
  have hA : (normalizedGaussianWishart z.1).PosSemidef := by
    rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr ((Complex.nonneg_iff.mp hZ.trace_nonneg).1)) hZ.nonneg
  have hB := gaussianProbeMatrix_posSemidef z.2
  have hTrace : τ.trace.re ≤ 1 := by
    change (normalizedGaussianWishart z.1).trace.re ≤ 1
    rw [normalizedGaussianWishart, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rcases eq_or_ne (gaussianProbeMatrix z.1).trace.re 0 with he | he
    · simp [he]
    · rw [inv_mul_cancel₀ he]
  have hNorm : ‖τ‖ ≤ 1 := hA.l2_opNorm_le_trace_re.trans hTrace
  have hNum : (τ * B).trace.re ≤ B.trace.re := by
    have hNormTrace := hB.norm_trace_mul_le τ
    rw [Matrix.trace_mul_comm] at hNormTrace
    exact (Complex.re_le_norm _).trans (hNormTrace.trans
      (mul_le_of_le_one_right ((Complex.nonneg_iff.mp hB.trace_nonneg).1) hNorm))
  unfold dimerAngle gaussianWishartAngular gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul, Fintype.card_fin, Nat.cast_ofNat]
  change (7 : ℝ) * ((τ * B).trace.re / B.trace.re) ≤ 7
  have hRat : (τ * B).trace.re / B.trace.re ≤ 1 := by
    rcases ((Complex.nonneg_iff.mp hB.trace_nonneg).1).eq_or_lt with hz | hp
    · have hz' : B.trace.re = 0 := hz.symm
      rw [hz', div_zero]
      norm_num
    · exact (div_le_one₀ hp).mpr hNum
  linarith

private theorem falling_eq_descFactorial (p k : ℕ) : falling p k = p.descFactorial k := by
  rw [falling, Nat.descFactorial_eq_prod_range, ← List.toFinset_range,
    List.prod_toFinset (fun i ↦ p - i) List.nodup_range]

private theorem gamma_ratio_eq_falling {p k : ℕ} (hp : k < p) :
    Real.Gamma (p : ℝ) / Real.Gamma ((p : ℝ) - k) = (falling (p - 1) k : ℝ) := by
  have hp' : p = (p - 1) + 1 := by omega
  have hk : p - k = (p - 1 - k) + 1 := by omega
  have hR : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hp'
  rw [← Nat.cast_sub hp.le, hk, Nat.cast_succ (p - 1 - k), hR,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, falling_eq_descFactorial]
  have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := k) (by omega)
  rw [div_eq_iff (by positivity : ((p - 1 - k).factorial : ℝ) ≠ 0)]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

def betaUpper (b k : ℕ) : ℚ :=
  (falling (7 * b - 1) k : ℚ) / ((7 ^ k * falling (b - 1) k : ℕ) : ℚ)

theorem betaUpper_nonneg (b k : ℕ) : 0 ≤ betaUpper b k := by
  unfold betaUpper
  positivity

private theorem betaUpper_eq_gamma {b k : ℕ} (hb : k < b) :
    (betaUpper b k : ℝ) =
      (7 : ℝ) ^ (-(k : ℝ)) * (Real.Gamma ((b : ℝ) - k) * Real.Gamma (b * 7 : ℕ) /
        (Real.Gamma b * Real.Gamma ((b * 7 : ℕ) - (k : ℝ)))) := by
  have hb7 : k < b * 7 := by omega
  have hz : 0 < (b : ℝ) - k := sub_pos.mpr (by exact_mod_cast hb)
  have hz7 : 0 < ((b * 7 : ℕ) : ℝ) - k := sub_pos.mpr (by exact_mod_cast hb7)
  have hG := gamma_ratio_eq_falling hb
  have hG7 := gamma_ratio_eq_falling hb7
  unfold betaUpper
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 7]
  change (falling (b * 7 - 1) k : ℝ) / (7 ^ k * falling (b - 1) k) = _
  rw [← hG7, ← hG, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hb' : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  push_cast at hz7 ⊢
  field_simp [(Real.Gamma_pos_of_pos hz).ne', (Real.Gamma_pos_of_pos hz7).ne',
    (Real.Gamma_pos_of_pos hb').ne']

theorem angle_inverse_nat_le {a b k : ℕ} (ha : 0 < a) (hk : k < b) :
    Integrable (fun z : DimerSample a b ↦ (dimerAngle z ^ k)⁻¹) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (dimerAngle z ^ k)⁻¹ ∂dimerLaw a b) ≤ (betaUpper b k : ℝ) := by
  let g (z : DimerSample a b) := (dimerAngle z ^ k)⁻¹
  have hg : Measurable g := (angle_measurable.pow_const _).inv
  have hPos := angle_ae_pos (a := a) ha (by omega : 0 < b)
  have hNN : 0 ≤ᵐ[dimerLaw a b] g := hPos.mono fun _ h ↦ inv_nonneg.mpr (pow_nonneg h.le _)
  have hEq : (fun z : DimerSample a b ↦ ENNReal.ofReal (dimerAngle z ^ (-(k : ℝ)))) =ᵐ[dimerLaw a b]
      fun z ↦ ENNReal.ofReal (g z) := by
    filter_upwards [hPos] with z hz
    simp only [g, Real.rpow_neg hz.le, Real.rpow_natCast]
  have h := gaussianWishartAngular_inverse_nat_le (I := Fin 7) ha hk (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  change (∫⁻ z : DimerSample a b, ENNReal.ofReal (dimerAngle z ^ (-(k : ℝ))) ∂dimerLaw a b) ≤ _ at h
  rw [lintegral_congr_ae hEq, ← ENNReal.ofReal_mul (by positivity), ← betaUpper_eq_gamma hk] at h
  have hFinite : HasFiniteIntegral g (dimerLaw a b) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hg.aestronglyMeasurable, hFinite⟩, ?_⟩
  have hBeta0 : (0 : ℝ) ≤ betaUpper b k := by exact_mod_cast betaUpper_nonneg b k
  rw [integral_eq_lintegral_of_nonneg_ae hNN hg.aestronglyMeasurable, ← ENNReal.toReal_ofReal hBeta0]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private def tailTerm (a b k : ℕ) : ℚ :=
  sqrtUpper (centeredMoment a b 12 * betaUpper b (2 * k))

private theorem angle_remainder_le {a b k : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (hk : 2 * k < b) :
    Integrable (fun z : DimerSample a b ↦ (1 - dimerAngle z) ^ 6 * (dimerAngle z ^ k)⁻¹)
      (dimerLaw a b) ∧
    (∫ z : DimerSample a b, (1 - dimerAngle z) ^ 6 * (dimerAngle z ^ k)⁻¹ ∂dimerLaw a b) ≤
      (tailTerm a b k : ℝ) := by
  let f (z : DimerSample a b) := (1 - dimerAngle z) ^ (6 : ℕ)
  let g (z : DimerSample a b) := (dimerAngle z ^ k)⁻¹
  have hf : Measurable f := (measurable_const.sub angle_measurable).pow_const _
  have hg : Measurable g := (angle_measurable.pow_const _).inv
  have hfLp : MemLp f 2 (dimerLaw a b) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show 6 * 2 = 12 by decide] using (centeredMoment_eq_integral ha hb 12).1
  have hInv := angle_inverse_nat_le (a := a) (by omega : 0 < a) hk
  have hgLp : MemLp g 2 (dimerLaw a b) := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    simpa only [g, ← inv_pow, ← pow_mul, Nat.mul_comm k 2] using hInv.1
  have hNN : 0 ≤ᵐ[dimerLaw a b] f := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hgNN : 0 ≤ᵐ[dimerLaw a b] g :=
    (angle_ae_pos (by omega) (by omega)).mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hNN hgNN
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [f, g, Real.rpow_ofNat, ← pow_mul, show (6 : ℕ) * 2 = 12 by decide,
    ← Real.sqrt_eq_rpow, inv_pow, Nat.mul_comm k 2] at hBound
  have hC := (centeredMoment_eq_integral ha hb 12).2
  have hC0 : 0 ≤ (centeredMoment a b 12 : ℝ) := by
    rw [← hC]
    exact integral_nonneg fun _ ↦ by positivity
  have hCQ : 0 ≤ centeredMoment a b 12 := by exact_mod_cast hC0
  refine ⟨hfLp.integrable_mul hgLp, hBound.trans ?_⟩
  rw [hC, ← Real.sqrt_mul hC0]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv.2 hC0)).trans ?_
  simpa only [Rat.cast_mul, tailTerm] using
    EightDimerCertificate.sqrt_le_sqrtUpper (mul_nonneg hCQ (betaUpper_nonneg b (2 * k)))

private def polynomial (a b : ℕ) : ℚ :=
  ((List.range 6).map fun j ↦ inverseTaylorCoeff (8 / 3) j * centeredMoment a b j).sum

private theorem polynomial_integral {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) :
    Integrable (fun z : DimerSample a b ↦ inverseTaylor (8 / 3) (dimerAngle z)) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, inverseTaylor (8 / 3) (dimerAngle z) ∂dimerLaw a b) = (polynomial a b : ℝ) := by
  have hInt (j : ℕ) (hj : j ∈ Finset.range 6) :
      Integrable (fun z : DimerSample a b ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - dimerAngle z) ^ j)
        (dimerLaw a b) := (centeredMoment_eq_integral ha hb j).1.const_mul _
  unfold inverseTaylor
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt, polynomial, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (centeredMoment_eq_integral ha hb j).2]
  simp only [Function.comp_apply, Rat.cast_mul]

/-- The explicit real upper bound for the angular inverse moment,
using degree five and the twelfth centered moment. -/
def angularUpper (a b : ℕ) : ℚ :=
  polynomial a b + 1913 / 1000 * (tailTerm a b 3 + 6 * tailTerm a b 2 + 21 * tailTerm a b 1)

theorem angular_inverse_eightThird_le {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) :
    Integrable (fun z : DimerSample a b ↦ dimerAngle z ^ (-(8 / 3 : ℝ))) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, dimerAngle z ^ (-(8 / 3 : ℝ)) ∂dimerLaw a b) ≤ (angularUpper a b : ℝ) := by
  let μ := dimerLaw a b
  let X (z : DimerSample a b) := dimerAngle z
  let T (z : DimerSample a b) := inverseTaylor (8 / 3) (X z)
  let r (k : ℕ) (z : DimerSample a b) := (1 - X z) ^ 6 * (X z ^ k)⁻¹
  let R (z : DimerSample a b) := r 3 z + 6 * r 2 z + 21 * r 1 z
  let f (z : DimerSample a b) := X z ^ (-(8 / 3 : ℝ))
  have hT := polynomial_integral ha hb
  have h₁ := angle_remainder_le ha hb (k := 1) (by omega)
  have h₂ := angle_remainder_le ha hb (k := 2) (by omega)
  have h₃ := angle_remainder_le ha hb (k := 3) (by omega)
  have hR : Integrable R μ := (h₃.1.add (h₂.1.const_mul _)).add (h₁.1.const_mul _)
  have hRest : Integrable (fun z ↦ T z + 1913 / 1000 * R z) μ := hT.1.add (hR.const_mul _)
  have hf : Measurable f := angle_measurable.pow_const _
  have hf0 : 0 ≤ᵐ[μ] f := (angle_ae_pos (by omega) (by omega)).mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hBound : ∀ᵐ z ∂μ, f z ≤ T z + 1913 / 1000 * R z := by
    filter_upwards [angle_ae_pos (a := a) (b := b) (by omega) (by omega)] with z hz
    have h := inverse_eightThird_le_taylor hz (angle_le_seven z)
    convert h using 1
    unfold R r
    rw [pow_one]
    ring
  have hfInt : Integrable f μ := hRest.mono' hf.aestronglyMeasurable (by
    filter_upwards [hf0, hBound] with z hNN hle
    rwa [Real.norm_of_nonneg hNN])
  refine ⟨hfInt, ?_⟩
  calc
    _ ≤ ∫ z, T z + 1913 / 1000 * R z ∂μ := integral_mono_ae hfInt hRest hBound
    _ = (polynomial a b : ℝ) +
          (1913 / 1000 : ℝ) * ((∫ z, r 3 z ∂μ) + 6 * (∫ z, r 2 z ∂μ) + 21 * ∫ z, r 1 z ∂μ) := by
      rw [integral_add hT.1 (hR.const_mul _), integral_const_mul, hT.2]
      have hI₃ : Integrable (r 3) μ := h₃.1
      have hI₂ : Integrable (fun z ↦ 6 * r 2 z) μ := h₂.1.const_mul _
      have hI₁ : Integrable (fun z ↦ 21 * r 1 z) μ := h₁.1.const_mul _
      have hI₃₂ : Integrable (fun z ↦ r 3 z + 6 * r 2 z) μ := hI₃.add hI₂
      unfold R
      rw [integral_add hI₃₂ hI₁, integral_add hI₃ hI₂, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      simp only [angularUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      gcongr
      · exact h₃.2
      · exact h₂.2
      · exact h₁.2


def radialMajorantQ (n : ℕ) : ℚ :=
  let x : ℚ := n
  ((87621172297 / 177147) + (4862698016 / 59049) * x +
    (4672052 / 243) * x ^ 2 + (2994299 / 729) * x ^ 3 +
    (62920 / 81) * x ^ 4 + (3322 / 27) * x ^ 5 +
    (44 / 3) * x ^ 6 + x ^ 7) / x ^ 7

theorem radialMajorantQ_cast (n : ℕ) :
    (radialMajorantQ n : ℝ) = checkerboardSevenRadialMajorant n := by
  unfold radialMajorantQ checkerboardSevenRadialMajorant
  push_cast
  rfl

/-- A dimer whose two earlier-neighbor counts are given by the indices
after adding one. -/
def dimerBlock (i j : Fin 3) : CheckerboardSevenBlock := .inr (.inr (i, j))

set_option maxHeartbeats 0 in
private theorem radial_angular_cubes_checked (i j : Fin 3) (h : 2 ≤ i.val + j.val) :
    radialMajorantQ ((dimerBlock i j).rows * 7) * radialMajorantQ ((dimerBlock i j).columns * 7) *
        angularUpper (dimerBlock i j).rows (dimerBlock i j).columns ^ 3 ≤
      checkerboardSevenInverseEndpoint (dimerBlock i j) 0 ^ 3 := by
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ 2 ≤ _ + _) h) | decide +kernel

/-- Convert a rational cubic bound into the Gaussian inverse moment, for both
the mixed block table and the fully traced minimal block. -/
theorem gaussianDimer_of_cubes {a c : ℕ} {q : ℚ} (ha : 7 ≤ a) (hc : 7 ≤ c)
    (hq : 0 ≤ q) (hCubes : radialMajorantQ (a * 7) * radialMajorantQ (c * 7) *
      angularUpper a c ^ 3 ≤ q ^ 3) :
    (∫⁻ z : DimerSample a c, ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
      ∂dimerLaw a c) ≤ ENNReal.ofReal (q : ℝ) := by
  let A : ℝ := angularUpper a c
  let p : ℝ := q
  have har : (14 : ℝ) ≤ ((a * 7 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ a * 7 by omega)
  have hcr : (14 : ℝ) ≤ ((c * 7 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ c * 7 by omega)
  have hA := angular_inverse_eightThird_le ha hc
  have hNN : 0 ≤ᵐ[dimerLaw a c] fun z : DimerSample a c ↦ dimerAngle z ^ (-(8 / 3 : ℝ)) :=
    (angle_ae_pos (a := a) (b := c) (by omega) (by omega)).mono fun _ hz ↦ Real.rpow_nonneg hz.le _
  have hA0 : 0 ≤ A := (integral_nonneg_of_ae hNN).trans hA.2
  have hAngle : (∫⁻ z : DimerSample a c, ENNReal.ofReal (dimerAngle z ^ (-(8 / 3 : ℝ)))
      ∂dimerLaw a c) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hA.1 hNN]
    exact ENNReal.ofReal_le_ofReal hA.2
  have hp : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  let R (n : ℕ) := checkerboardSevenRadialMoment n (8 / 3)
  have hR {n : ℕ} (hn : (14 : ℝ) ≤ n) : 0 ≤ R n := by
    have hn' : 0 < (n : ℝ) := by linarith
    have hShape : 0 < (n : ℝ) - 8 / 3 := by linarith
    unfold R checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos hn', Real.Gamma_pos_of_pos hShape]
  have hRa := hR har
  have hRc := hR hcr
  have hQ : checkerboardSevenRadialMajorant (a * 7 : ℕ) *
      checkerboardSevenRadialMajorant (c * 7 : ℕ) * A ^ 3 ≤ p ^ 3 := by
    have hQ := show (radialMajorantQ (a * 7) * radialMajorantQ (c * 7) * angularUpper a c ^ 3 : ℝ) ≤
        (q : ℝ) ^ 3 by exact_mod_cast hCubes
    simpa only [Rat.cast_mul, radialMajorantQ_cast, Rat.cast_pow] using hQ
  have hMoment : R (a * 7) * R (c * 7) * A ≤ p := by
    have h3 : (R (a * 7) * R (c * 7) * A) ^ 3 ≤ p ^ 3 := by
      rw [mul_pow, mul_pow]
      refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hA0 _)).trans hQ
      exact mul_le_mul (checkerboardSeven_radial_cube_le_majorant har)
        (checkerboardSeven_radial_cube_le_majorant hcr) (pow_nonneg hRc _)
        ((pow_nonneg hRa _).trans (checkerboardSeven_radial_cube_le_majorant har))
    by_contra! hlt
    exact (not_lt_of_ge h3) (pow_lt_pow_left₀ hlt hp (by decide : 3 ≠ 0))
  have hF := checkerboardSeven_dimer_inverse_factor (D := 7) (a := a) (b := c) (by decide)
    (by linarith : (8 / 3 : ℝ) < ↑(a * 7)) (by linarith : (8 / 3 : ℝ) < ↑(c * 7))
  rw [hF]
  change ENNReal.ofReal (R (a * 7)) * ENNReal.ofReal (R (c * 7)) *
      (∫⁻ z : DimerSample a c, ENNReal.ofReal (dimerAngle z ^ (-(8 / 3 : ℝ))) ∂dimerLaw a c) ≤ _
  refine (mul_le_mul' le_rfl hAngle).trans ?_
  rw [← ENNReal.ofReal_mul hRa, ← ENNReal.ofReal_mul (mul_nonneg hRa hRc)]
  exact ENNReal.ofReal_le_ofReal hMoment

/-- Six no-gift dimer rows of the existing routing table. The proof
uses the original product Gaussian law and the earlier-neighbor rows
and columns of the precise block. -/
theorem gaussianDimer_noGifts_endpoint (i j : Fin 3) (h : 2 ≤ i.val + j.val) :
    let b := dimerBlock i j
    (∫⁻ z : DimerSample b.rows b.columns,
      ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
      ∂dimerLaw b.rows b.columns) ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b 0 : ℝ) := by
  dsimp only
  let b := dimerBlock i j
  let a := b.rows
  let c := b.columns
  have ha : 7 ≤ a := by
    fin_cases i <;> norm_num [a, b, dimerBlock, CheckerboardSevenBlock.rows,
      CheckerboardSevenBlock.blackCount, CheckerboardSevenBlock.firstEarlier]
  have hc : 7 ≤ c := by
    fin_cases j <;> norm_num [c, b, dimerBlock, CheckerboardSevenBlock.columns,
      CheckerboardSevenBlock.internalEdge, CheckerboardSevenBlock.whiteEarlier]
  exact gaussianDimer_of_cubes ha hc (by unfold checkerboardSevenInverseEndpoint; positivity)
    (radial_angular_cubes_checked i j h)

end PEPSProofs.ReadoutBorn.SevenDimerCertificate
