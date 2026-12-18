import PEPSProofs.CheckerboardWardTrace
import PEPSProofs.CheckerboardWardComponents

/-! The finite contraction after expanding all three white-site Haar
averages in fd:eq:checker6purity. Only selected legs act on the last
two copies. No bound on any permutation term is assumed. -/

open Matrix Finset ManyBody
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L V D I : Type*} [Fintype L] [DecidableEq L]
  (J : Finset L) (g : I → Equiv.Perm V)

def cbWardLocalPerms (s : J → Equiv.Perm V) (t : (Jᶜ : Finset L) → I)
    (l : L) : Equiv.Perm V :=
  if hl : l ∈ J then s ⟨l, hl⟩ else g (t ⟨l, mem_compl.mpr hl⟩)

theorem cbWard_selected_perm (s : J → Equiv.Perm V) (t : (Jᶜ : Finset L) → I)
    (l : J) : cbWardLocalPerms J g s t l = s l := by
  simp [cbWardLocalPerms, l.property]

variable [DecidableEq V] [Fintype D]
  (a b : V) (A : V → Matrix (L → D) (L → D) ℂ)

def cbWardKeepWeight (c : Equiv.Perm V → ℂ) (p : Equiv.Perm V) :=
  if p a ≠ a ∧ p b ≠ b then ‖c p‖ else 0

theorem cbWard_keep_nonneg (c : Equiv.Perm V → ℂ) (p : Equiv.Perm V) :
    0 ≤ cbWardKeepWeight a b c p := by
  unfold cbWardKeepWeight
  split <;> simp

structure CbWardSignalInput : Prop where
  distinct : a ≠ b
  equal : A a = A b
  density : ∀ v, v ≠ a → v ≠ b → (A v).PosSemidef ∧ (A v).trace = 1
  traceless : ∀ l ∈ J, regionMatrix (A a) ({l}ᶜ : Finset L) = 0

variable [Fintype V]

theorem cbWard_discard_fixed (h : CbWardSignalInput J a b A)
    (s : J → Equiv.Perm V) (t : (Jᶜ : Finset L) → I)
    (l : J) (hl : ¬ (s l a ≠ a ∧ s l b ≠ b)) :
    cbWardContraction (cbWardLocalPerms J g s t) A = 0 := by
  have hz := h.traceless l l.property
  by_cases ha : s l a = a
  · exact cbWard_fixed_zero _ A (by rw [cbWard_selected_perm, ha]) hz
  · rw [h.equal] at hz
    have hb : s l b = b := by tauto
    exact cbWard_fixed_zero _ A (by rw [cbWard_selected_perm, hb]) hz

variable [Nonempty D] [DecidableEq D]

theorem cbWard_weighted_term (h : CbWardSignalInput J a b A)
    (hg : ∀ i, g i a = a ∧ g i b = b)
    (c : Equiv.Perm V → ℂ) (s : J → Equiv.Perm V) (t : (Jᶜ : Finset L) → I) :
    (∏ l, ‖c (s l)‖) * ‖cbWardContraction (cbWardLocalPerms J g s t) A‖ ≤
      (∏ l, cbWardKeepWeight a b c (s l)) * ‖regionMatrix (A a) J‖ ^ 2 := by
  by_cases hk : ∀ l, s l a ≠ a ∧ s l b ≠ b
  · simp only [cbWardKeepWeight, ite_eq_left (hk _)]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ ↦ norm_nonneg _)
    refine cbWard_two_signal _ A a b h.distinct h.equal J h.density ?_
    intro v hv
    ext l
    rw [cbWard_moved]
    by_cases hl : l ∈ J
    · rw [cbWardLocalPerms, dite_eq_left hl]
      rcases hv with rfl | rfl
      · exact iff_of_true (hk ⟨l, hl⟩).1 hl
      · exact iff_of_true (hk ⟨l, hl⟩).2 hl
    · rw [cbWardLocalPerms, dite_eq_right hl]
      rcases hv with rfl | rfl <;> simp [hl, (hg _).1, (hg _).2]
  · obtain ⟨l, hl⟩ := not_forall.mp hk
    rw [cbWard_discard_fixed J g a b A h s t l hl, norm_zero, mul_zero]
    exact mul_nonneg (prod_nonneg fun _ _ ↦ cbWard_keep_nonneg _ _ _ _) (sq_nonneg _)

variable [Fintype I]

def cbWardExpansion (c : Equiv.Perm V → ℂ) (d : I → ℂ) :=
  ∑ t : (Jᶜ : Finset L) → I, ∑ s : J → Equiv.Perm V,
    (∏ l, d (t l)) * ((∏ l, c (s l)) * cbWardContraction (cbWardLocalPerms J g s t) A)

theorem cbWard_expansion_bound (h : CbWardSignalInput J a b A)
    (hg : ∀ i, g i a = a ∧ g i b = b) (c : Equiv.Perm V → ℂ) (d : I → ℂ) :
    ‖cbWardExpansion J g A c d‖ ≤
      (∑ i, ‖d i‖) ^ (Fintype.card L - J.card) *
        (∑ p, cbWardKeepWeight a b c p) ^ J.card * ‖regionMatrix (A a) J‖ ^ 2 := by
  have ht := Fintype.prod_sum (fun (_ : (Jᶜ : Finset L)) i ↦ ‖d i‖)
  have hs := Fintype.prod_sum (fun (_ : J) ↦ cbWardKeepWeight a b c)
  simp only [prod_const, card_univ, Fintype.card_coe, card_compl] at ht hs
  rw [cbWardExpansion, ht, hs, sum_mul_sum]
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ ↦ ?_)
  simp only [norm_mul, norm_prod, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cbWard_weighted_term J g a b A h hg c s t)
    (prod_nonneg fun _ _ ↦ norm_nonneg _)

variable {k : ℕ}

/-- A permutation on density copies fixes both appended signals. -/
def cbWardDensityOnly (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+2)) :=
  p.extendDomain (Fin.castLEEmb (by omega)).toEquivRange

theorem cbWard_density_only (p : Equiv.Perm (Fin k)) (i : Fin (k+2)) (hi : k ≤ i.val) :
    cbWardDensityOnly p i = i := by
  rw [cbWardDensityOnly, Equiv.Perm.extendDomain_apply_not_subtype]
  rintro ⟨j, rfl⟩
  exact (Nat.not_lt.mpr hi) j.isLt

theorem cbWard_three_leg (hL : Fintype.card L = 3)
    (second : Bool) (u v : Fin (k+2)) (hu : k ≤ u.val) (hv : k ≤ v.val)
    (M : Fin (k+2) → Matrix (L → D) (L → D) ℂ) (h : CbWardSignalInput J u v M)
    (c : Equiv.Perm (Fin (k+2)) → ℂ) (d : Equiv.Perm (Fin k) → ℂ)
    (hc : (∑ p, cbWardKeepWeight u v c p) / cbWardSignalFactor = cbWardHaarPrice second true)
    (hd : (∑ p, ‖d p‖) = cbWardHaarPrice second false) :
    ‖cbWardExpansion J cbWardDensityOnly M c d‖ ≤
      cbWardLegPrice second J.card * (cbWardSignalFactor ^ J.card * ‖regionMatrix (M u) J‖ ^ 2) := by
  refine (cbWard_expansion_bound J cbWardDensityOnly u v M h
    (fun p ↦ ⟨cbWard_density_only p _ hu, cbWard_density_only p _ hv⟩) c d).trans_eq ?_
  have hf : cbWardSignalFactor ≠ 0 := by rw [cbWard_signal_factor]; norm_num
  rw [(div_eq_iff hf).mp hc, hL, hd, cbWardLegPrice, mul_pow]
  ring

def cbWardExpansion4 (M : Fin 4 → Matrix (L → D) (L → D) ℂ) :=
  cbWardExpansion J cbWardDensityOnly M
    (cbWardHaarCoeff (by decide) cbWardAll4 cbWardDensity4 (1 / 6))
    (cbWardHaarCoeff (by decide) cbWardPair 1 0)

theorem cbWard_expansion_four (hL : Fintype.card L = 3)
    (M : Fin 4 → Matrix (L → D) (L → D) ℂ) (h : CbWardSignalInput J 2 3 M) :
    ‖cbWardExpansion4 J M‖ ≤
      cbWardLegPrice false J.card * (cbWardSignalFactor ^ J.card * ‖regionMatrix (M 2) J‖ ^ 2) := by
  refine cbWard_three_leg (k := 2) J hL false 2 3 (by decide) (by decide) M h
    (cbWardHaarCoeff (by decide) cbWardAll4 cbWardDensity4 (1 / 6))
    (cbWardHaarCoeff (by decide) cbWardPair 1 0) ?_ rfl
  simp [cbWardKeepWeight, cbWardHaarPrice, cbWardKeep4]

def cbWardExpansion6 (M : Fin 6 → Matrix (L → D) (L → D) ℂ) :=
  cbWardExpansion J cbWardDensityOnly M
    (cbWardHaarCoeff (by decide) cbWardAll6 cbWardDensity6 (1 / 6))
    (cbWardHaarCoeff (by decide) cbWardAll4 cbWardDensity4 0)

theorem cbWard_expansion_six (hL : Fintype.card L = 3)
    (M : Fin 6 → Matrix (L → D) (L → D) ℂ) (h : CbWardSignalInput J 4 5 M) :
    ‖cbWardExpansion6 J M‖ ≤
      cbWardLegPrice true J.card * (cbWardSignalFactor ^ J.card * ‖regionMatrix (M 4) J‖ ^ 2) := by
  refine cbWard_three_leg (k := 4) J hL true 4 5 (by decide) (by decide) M h
    (cbWardHaarCoeff (by decide) cbWardAll6 cbWardDensity6 (1 / 6))
    (cbWardHaarCoeff (by decide) cbWardAll4 cbWardDensity4 0) ?_ rfl
  simp [cbWardKeepWeight, cbWardHaarPrice, cbWardKeep6]

end PEPSProofs.ReadoutBorn
