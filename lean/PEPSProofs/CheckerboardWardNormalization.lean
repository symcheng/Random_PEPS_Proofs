import PEPSProofs.CheckerboardWardProduct

/-! The denominator of the two mixed purity ratios. The sole surviving
two-copy permutation is the swap at every selected white site. -/

open Matrix Finset ManyBody
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L D : Type*} [DecidableEq L] (J : Finset L)

def cbWardSwapAt (l : L) : Equiv.Perm (Fin 2) :=
  if l ∈ J then cbWardPair else 1

theorem cbWard_cut_swap (x y : J → D)
    (c d : ComplConfig (fun _ ↦ D) J) (v : Fin 2) :
    let f := (cutEquiv (fun _ ↦ D) J).symm
    let z := (finTwoArrowEquiv (L → D)).symm (f (x, c), f (y, d))
    (fun l ↦ z ((cbWardSwapAt J l).symm v) l) =
      (finTwoArrowEquiv (L → D)).symm (f (y, c), f (x, d)) v := by
  intro f z
  funext l
  by_cases h : l ∈ J
  · rw [cbWardSwapAt, ite_eq_left h]
    fin_cases v
    · change f (y, d) l = f (y, c) l
      rw [cutEquiv_symm_apply_mem _ _ h, cutEquiv_symm_apply_mem _ _ h]
    · change f (x, c) l = f (x, d) l
      rw [cutEquiv_symm_apply_mem _ _ h, cutEquiv_symm_apply_mem _ _ h]
  · rw [cbWardSwapAt, ite_eq_right h]
    fin_cases v
    · change f (x, c) l = f (y, c) l
      rw [cutEquiv_symm_apply_not_mem _ _ h, cutEquiv_symm_apply_not_mem _ _ h]
    · change f (y, d) l = f (x, d) l
      rw [cutEquiv_symm_apply_not_mem _ _ h, cutEquiv_symm_apply_not_mem _ _ h]

variable [Fintype L] [Fintype D] (M : Matrix (L → D) (L → D) ℂ)

theorem cbWard_swap_contraction :
    cbWardContraction (cbWardSwapAt J) (fun _ ↦ M) =
      ∑ x, ∑ y, regionMatrix M J x y * regionMatrix M J y x := by
  let e := cutEquiv (fun _ ↦ D) J
  let u := ((finTwoArrowEquiv (L → D)).trans (e.prodCongr e)).trans
    (Equiv.prodProdProdComm _ _ _ _)
  rw [cbWardContraction, ← u.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [regionMatrix_apply, regionMatrix_apply, sum_mul_sum]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
  rw [Fin.prod_univ_two]
  have hs := cbWard_cut_swap J x y c d
  dsimp only at hs
  change M _ (fun l ↦ (finTwoArrowEquiv (L → D)).symm
    (e.symm (x, c), e.symm (y, d)) ((cbWardSwapAt J l).symm 0) l) *
    M _ (fun l ↦ (finTwoArrowEquiv (L → D)).symm
    (e.symm (x, c), e.symm (y, d)) ((cbWardSwapAt J l).symm 1) l) = _
  rw [hs 0, hs 1]
  rfl

theorem cbWard_swap_norm (hM : M.IsHermitian) :
    cbWardContraction (cbWardSwapAt J) (fun _ ↦ M) = ((‖regionMatrix M J‖ ^ 2 : ℝ) : ℂ) := by
  have hr : (regionMatrix M J).IsHermitian :=
    Matrix.partialTraceRight_isHermitian (hM.submatrix _)
  rw [cbWard_swap_contraction, Matrix.frobenius_norm_sq_eq_sum]
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [← hr.apply y x, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

def cbWardSignalPerms (s : J → Equiv.Perm (Fin 2)) : L → Equiv.Perm (Fin 2) :=
  cbWardLocalPerms J (fun _ : Unit ↦ 1) s (fun _ ↦ ())

def cbWardExpansion2 :=
  ∑ s : J → Equiv.Perm (Fin 2),
    (∏ l, cbWardHaarCoeff (by decide) cbWardPair 1 (1 / 6) (s l)) *
      cbWardContraction (cbWardSignalPerms J s) (fun _ ↦ M)

theorem cbWard_pair_killed (hz : ∀ l ∈ J, regionMatrix M ({l}ᶜ : Finset L) = 0)
    (s : J → Equiv.Perm (Fin 2)) (hs : s ≠ fun _ ↦ cbWardPair) :
    cbWardContraction (cbWardSignalPerms J s) (fun _ ↦ M) = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hs
  have hp : s l = 1 ∨ s l = cbWardPair := by
    simpa only [cbWard_pair_univ, Finset.mem_insert, Finset.mem_singleton] using mem_univ (s l)
  refine cbWard_fixed_zero _ _ (v := 0) (l := l.val) ?_ (hz _ l.property)
  rw [cbWardSignalPerms, cbWard_selected_perm, hp.resolve_right hl]
  rfl

theorem cbWard_expansion_pair (hM : M.IsHermitian)
    (hz : ∀ l ∈ J, regionMatrix M ({l}ᶜ : Finset L) = 0) :
    cbWardExpansion2 J M =
      ((cbWardSignalFactor ^ J.card * ‖regionMatrix M J‖ ^ 2 : ℝ) : ℂ) := by
  have he : cbWardSignalPerms J (fun _ ↦ cbWardPair) = cbWardSwapAt J := by
    funext l
    by_cases hl : l ∈ J <;> simp [cbWardSignalPerms, cbWardLocalPerms, cbWardSwapAt, hl]
  rw [cbWardExpansion2, sum_eq_single (fun _ ↦ cbWardPair)]
  · rw [he, cbWard_swap_norm J M hM, prod_const, card_univ, Fintype.card_coe,
      cbWard_haar_pair, cbWard_pair_prices.2, cbWard_signal_factor]
    push_cast
    norm_num
  · intro s _ hs
    rw [cbWard_pair_killed J M hz s hs, mul_zero]
  · simp

variable [Nonempty D] [DecidableEq D]

/-- Both finite sums with their common two-copy denominator. No
positivity or nonvanishing of the signal weight is required. -/
theorem cbWard_expansion_prices (hL : Fintype.card L = 3)
    (X : Fin 4 → Matrix (L → D) (L → D) ℂ) (Y : Fin 6 → Matrix (L → D) (L → D) ℂ)
    (hx : CbWardSignalInput J 2 3 X) (hy : CbWardSignalInput J 4 5 Y)
    (he : X 2 = Y 4) (hh : (X 2).IsHermitian) :
    ‖cbWardExpansion4 J X‖ ≤ cbWardLegPrice false J.card * (cbWardExpansion2 J (X 2)).re ∧
    ‖cbWardExpansion6 J Y‖ ≤ cbWardLegPrice true J.card * (cbWardExpansion2 J (X 2)).re := by
  rw [cbWard_expansion_pair J _ hh hx.traceless, Complex.ofReal_re]
  refine ⟨cbWard_expansion_four J hL X hx, ?_⟩
  rw [he]
  exact cbWard_expansion_six J hL Y hy

/-- The numerical bounds before identifying the expansions with the
three-site averages of the Born-weighted observables. -/
theorem cbWard_finite_purity (hL : Fintype.card L = 3)
    (X : Fin 4 → Matrix (L → D) (L → D) ℂ) (Y : Fin 6 → Matrix (L → D) (L → D) ℂ)
    (hx : CbWardSignalInput J 2 3 X) (hy : CbWardSignalInput J 4 5 Y)
    (he : X 2 = Y 4) (hh : (X 2).IsHermitian) :
    ‖cbWardExpansion4 J X‖ ≤ 274 / 1000 * (cbWardExpansion2 J (X 2)).re ∧
    ‖cbWardExpansion6 J Y‖ ≤ 94 / 1000 * (cbWardExpansion2 J (X 2)).re := by
  obtain ⟨h₁, h₂⟩ := cbWard_expansion_prices J hL X Y hx hy he hh
  obtain ⟨hp, hq⟩ := cbWard_leg_prices ((card_le_univ J).trans_eq hL)
  have hn : 0 ≤ (cbWardExpansion2 J (X 2)).re := by
    rw [cbWard_expansion_pair J _ hh hx.traceless, Complex.ofReal_re, cbWard_signal_factor]
    positivity
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hp.le hn),
    h₂.trans (mul_le_mul_of_nonneg_right hq.le hn)⟩

end PEPSProofs.ReadoutBorn
