import PEPSProofs.CheckerboardWardAverage

/-! Splitting consecutive groups of density and signal copies. The
Kronecker product below groups the copy indices, not the site indices. -/

open Matrix TensorPower MeasureTheory Finset
open scoped Matrix Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L D : Type*} {k m : ℕ}

def cbWardSplit (k m : ℕ) (D : Type*) : (Fin (k+m) → D) ≃ (Fin k → D) × (Fin m → D) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl D)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def cbWardJoin (C : Matrix (Fin k → D) (Fin k → D) ℂ)
    (B : Matrix (Fin m → D) (Fin m → D) ℂ) :=
  (C ⊗ₖ B).submatrix (cbWardSplit k m D) (cbWardSplit k m D)

theorem cbWard_join_apply (C : Matrix (Fin k → D) (Fin k → D) ℂ)
    (B : Matrix (Fin m → D) (Fin m → D) ℂ) (x y : Fin (k+m) → D) :
    cbWardJoin C B x y = C (x ∘ Fin.castAdd m) (y ∘ Fin.castAdd m) *
      B (x ∘ Fin.natAdd k) (y ∘ Fin.natAdd k) := by
  rfl

theorem cbWard_join_input (A : Fin k → Matrix D D ℂ) (B : Fin m → Matrix D D ℂ) :
    rectKronecker (Fin.append A B) = cbWardJoin (rectKronecker A) (rectKronecker B) := by
  ext x y
  simp only [cbWard_join_apply, rectKronecker_apply, Function.comp_apply]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem cbWard_join_site [Fintype L] (R : L → Matrix (Fin k → D) (Fin k → D) ℂ)
    (T : L → Matrix (Fin m → D) (Fin m → D) ℂ) :
    cbWardSiteOp (fun l ↦ cbWardJoin (R l) (T l)) =
      cbWardJoin (cbWardSiteOp R) (cbWardSiteOp T) := by
  ext x y
  simp only [cbWard_join_apply, cbWard_site_apply, Function.comp_apply, Finset.prod_mul_distrib]
  rfl

variable [Fintype D]

theorem cbWard_join_mul (C C' : Matrix (Fin k → D) (Fin k → D) ℂ)
    (B B' : Matrix (Fin m → D) (Fin m → D) ℂ) :
    cbWardJoin C B * cbWardJoin C' B' = cbWardJoin (C * C') (B * B') := by
  unfold cbWardJoin
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem cbWard_eval_join [Fintype L] [DecidableEq L]
    (A : Fin k → Matrix (L → D) (L → D) ℂ) (B : Fin m → Matrix (L → D) (L → D) ℂ)
    (R : L → Matrix (Fin k → D) (Fin k → D) ℂ) (T : L → Matrix (Fin m → D) (Fin m → D) ℂ) :
    cbWardEval (Fin.append A B) (fun l ↦ cbWardJoin (R l) (T l)) =
      cbWardEval A R * cbWardEval B T := by
  unfold cbWardEval
  rw [cbWard_join_input, cbWard_join_site, cbWard_join_mul, cbWardJoin,
    Matrix.trace_submatrix_equiv, Matrix.trace_kronecker]

variable [DecidableEq D]

omit [Fintype D] in
theorem cbWard_join_power (M : Matrix D D ℂ) :
    tensorPow (k := k+m) M =
      cbWardJoin (tensorPow (k := k) M) (tensorPow (k := m) M) := by
  ext x y
  simp only [cbWard_join_apply, tensorPow_apply, Function.comp_apply]
  rw [Fin.prod_univ_add]

theorem cbWard_rotate_one (u : unitaryGroup D ℂ) :
    cbWardRotate (1 : Matrix (Fin k → D) (Fin k → D) ℂ) u = 1 := by
  rw [cbWardRotate, Matrix.mul_one, ← tensorPow_mul,
    show (u : Matrix D D ℂ) * (star u : Matrix D D ℂ) = 1 from u.property.2, tensorPow_one]

theorem cbWard_twirl_one :
    unitaryTwirl (1 : Matrix (Fin k → D) (Fin k → D) ℂ) = 1 := by
  ext x y
  change (∫ u, cbWardRotate (1 : Matrix (Fin k → D) (Fin k → D) ℂ) u x y ∂unitaryHaar D) = _
  simp only [cbWard_rotate_one, integral_const, probReal_univ, one_smul]

theorem cbWard_rotate_join (C : Matrix (Fin k → D) (Fin k → D) ℂ)
    (B : Matrix (Fin m → D) (Fin m → D) ℂ) (u : unitaryGroup D ℂ) :
    cbWardRotate (cbWardJoin C B) u = cbWardJoin (cbWardRotate C u) (cbWardRotate B u) := by
  unfold cbWardRotate
  rw [cbWard_join_power (k := k) (m := m), cbWard_join_power (k := k) (m := m),
    cbWard_join_mul, cbWard_join_mul]

theorem cbWard_twirl_join_one (C : Matrix (Fin k → D) (Fin k → D) ℂ) :
    unitaryTwirl (cbWardJoin C (1 : Matrix (Fin m → D) (Fin m → D) ℂ)) =
      cbWardJoin (unitaryTwirl C) (1 : Matrix (Fin m → D) (Fin m → D) ℂ) := by
  ext x y
  change (∫ u, cbWardRotate (cbWardJoin C 1) u x y ∂unitaryHaar D) = _
  simp only [cbWard_rotate_join, cbWard_rotate_one, cbWard_join_apply, integral_mul_const]
  rfl

omit [Fintype D] in
theorem cbWard_join_extend (C : Matrix (Fin k → D) (Fin k → D) ℂ) :
    cbWardJoin C (1 : Matrix (Fin 2 → D) (Fin 2 → D) ℂ) = cbWardExtend C := by
  ext y x
  have he : y ∘ Fin.natAdd k = x ∘ Fin.natAdd k ↔
      ∀ v : Fin (k+2), k ≤ v.val → x v = y v := by
    constructor
    · intro h v
      refine Fin.addCases (fun i hi ↦ ?_) (fun i _ ↦ (congrFun h i).symm) v
      exact False.elim (i.isLt.not_ge hi)
    · intro h
      exact funext fun i ↦ (h _ (Nat.le_add_right k i.val)).symm
  rw [cbWard_join_apply, Matrix.one_apply, cbWardExtend]
  simp only [he, mul_ite, mul_one, mul_zero]
  rfl

/- One virtual leg with its physical register. The register need not be a qubit. -/
namespace HigherWard

abbrev White (p : ℕ) := Fin 6 × Fin p
abbrev Op (L : Type*) (p : ℕ) := Matrix (L → White p) (L → White p) ℂ
abbrev Rotations (L : Type*) (p : ℕ) := L → unitaryGroup (White p) ℂ

def pairProbe (p : ℕ) :=
  cbWardLegOperator (Fin 6) (Fin p) cbWardPair -
    (1 / 6 : ℂ) • cbWardLegOperator (Fin 6) (Fin p) (1 : Equiv.Perm (Fin 2))

def densityProbe (p : ℕ) := cbWardLegOperator (Fin 6) (Fin p) cbWardPair

end HigherWard

open HigherWard

def cbWardLegPerm {r : ℕ} (τ : Equiv.Perm (Fin k)) (x : Fin k → White r) :
    Fin k → White r := fun i ↦ ((x (τ.symm i)).1, (x i).2)

theorem cbWard_leg_apply {r : ℕ} (τ : Equiv.Perm (Fin k)) (x y : Fin k → White r) :
    cbWardLegOperator (Fin 6) (Fin r) τ y x =
      if cbWardLegPerm τ x = y then 1 else 0 := by
  let e := cbWardSeparate (Fin 6) (Fin r) k
  have he : cbWardLegPerm τ x = y ↔
      TensorPower.copyPerm (Fin 6) k τ (e x).1 = (e y).1 ∧ (e y).2 = (e x).2 := by
    rw [← e.injective.eq_iff, Prod.mk.injEq, show (e y).2 = (e x).2 ↔ (e x).2 = (e y).2 from eq_comm]
    rfl
  simp only [cbWardLegOperator, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    PermutationRepresentation.permOp_apply_apply, Matrix.one_apply, he, ite_and,
    ite_mul, one_mul, zero_mul]
  rfl

theorem cbWard_leg_join {r : ℕ} (τ : Equiv.Perm (Fin (k+m)))
    (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin m))
    (hp : ∀ i, τ.symm (Fin.castAdd m i) = Fin.castAdd m (p.symm i))
    (hq : ∀ i, τ.symm (Fin.natAdd k i) = Fin.natAdd k (q.symm i)) :
    cbWardLegOperator (Fin 6) (Fin r) τ =
      cbWardJoin (cbWardLegOperator (Fin 6) (Fin r) p) (cbWardLegOperator (Fin 6) (Fin r) q) := by
  ext y x
  have he : cbWardLegPerm τ x = y ↔
      cbWardLegPerm p (x ∘ Fin.castAdd m) = y ∘ Fin.castAdd m ∧
      cbWardLegPerm q (x ∘ Fin.natAdd k) = y ∘ Fin.natAdd k := by
    rw [funext_iff, funext_iff (f := cbWardLegPerm p _), funext_iff (f := cbWardLegPerm q _)]
    simp only [cbWardLegPerm, Function.comp_apply]
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa only [hp] using h (Fin.castAdd m i),
        fun i ↦ by simpa only [hq] using h (Fin.natAdd k i)⟩
    · rintro ⟨h₁, h₂⟩ i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · rw [hp]; exact h₁ j
      · rw [hq]; exact h₂ j
  simp only [cbWard_join_apply, cbWard_leg_apply, he, ite_and, ite_mul, one_mul, zero_mul]

abbrev cbWardDensityProbe (p : Equiv.Perm (Fin k)) :=
  cbWardWhiteProbe p 1 0

abbrev cbWardSignalProbe := cbWardWhiteProbe cbWardPair 1 (1 / 6)

theorem cbWard_probe_join (τ ρ : Equiv.Perm (Fin (k+2))) (p : Equiv.Perm (Fin k)) (s : ℂ)
    (h₁ : ∀ i, τ.symm (Fin.castAdd 2 i) = Fin.castAdd 2 (p.symm i))
    (h₂ : ∀ i, τ.symm (Fin.natAdd k i) = Fin.natAdd k (cbWardPair.symm i))
    (h₃ : ∀ i, ρ.symm (Fin.castAdd 2 i) = Fin.castAdd 2 (p.symm i))
    (h₄ : ∀ i : Fin 2, ρ.symm (Fin.natAdd k i) = Fin.natAdd k i) :
    cbWardWhiteProbe τ ρ s =
      cbWardJoin (cbWardDensityProbe p) (cbWardWhiteProbe cbWardPair 1 s) := by
  unfold cbWardDensityProbe cbWardWhiteProbe
  rw [zero_smul, sub_zero, cbWard_leg_join _ _ _ h₁ h₂,
    cbWard_leg_join ρ p (1 : Equiv.Perm (Fin 2)) h₃ h₄]
  ext
  simp only [cbWard_join_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem cbWard_density_four :
    cbWardWhiteProbe cbWardAll4 cbWardDensity4 0 =
      cbWardJoin (cbWardDensityProbe cbWardPair) (cbWardDensityProbe cbWardPair) :=
  cbWard_probe_join _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem cbWard_probe_four_join :
    cbWardWhiteProbe cbWardAll4 cbWardDensity4 (1 / 6) =
      cbWardJoin (cbWardDensityProbe cbWardPair) cbWardSignalProbe := by
  exact cbWard_probe_join _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem cbWard_probe_six_join :
    cbWardWhiteProbe cbWardAll6 cbWardDensity6 (1 / 6) =
      cbWardJoin (cbWardWhiteProbe cbWardAll4 cbWardDensity4 0) cbWardSignalProbe := by
  have hp : cbWardWhiteProbe cbWardAll4 cbWardDensity4 0 = cbWardDensityProbe cbWardAll4 := by
    simp [cbWardDensityProbe, cbWardWhiteProbe]
  rw [hp]
  exact cbWard_probe_join _ _ _ _ (by decide) (by decide) (by decide) (by decide)

variable [Fintype L] [DecidableEq L]

omit [DecidableEq D] in
theorem cbWard_test_join (J : Finset L)
    (A : Fin k → Matrix (L → D) (L → D) ℂ) (B : Fin m → Matrix (L → D) (L → D) ℂ)
    (R : Matrix (Fin k → D) (Fin k → D) ℂ) (S T : Matrix (Fin m → D) (Fin m → D) ℂ) :
    cbWardTest J (Fin.append A B) (cbWardJoin R S) (cbWardJoin R T) =
      cbWardEval A (fun _ ↦ R) * cbWardTest J B S T := by
  have he (l : L) : (if l ∈ J then cbWardJoin R S else cbWardJoin R T) =
      cbWardJoin R (if l ∈ J then S else T) := by split <;> rfl
  unfold cbWardTest
  rw [← cbWard_site_observable, ← cbWard_site_observable]
  simp only [he]
  exact cbWard_eval_join A B (fun _ ↦ R) (fun l ↦ if l ∈ J then S else T)

theorem cbWard_spin_append (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (B : Fin m → Matrix (L → D) (L → D) ℂ) (U : L → unitaryGroup D ℂ) :
    (fun v ↦ cbWardSpin U (Fin.append A B v)) =
      Fin.append (fun v ↦ cbWardSpin U (A v)) (fun v ↦ cbWardSpin U (B v)) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

theorem cbWard_integrable_test (J : Finset L) (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (C B : Matrix (Fin k → D) (Fin k → D) ℂ) :
    Integrable (fun U ↦ cbWardTest J (fun v ↦ cbWardSpin U (A v)) C B) (cbWardHaar L D) := by
  have ht := cbWard_integrable_eval A (fun l ↦ if l ∈ J then C else B)
  simp only [cbWardEval, cbWard_site_observable] at ht
  exact ht

/-- Density and signal are tested using the very same sample on each
site. The average of their product retains that shared randomness. -/
theorem cbWard_average_join (J : Finset L) (A : Fin k → Matrix (L → D) (L → D) ℂ)
    (B : Fin 2 → Matrix (L → D) (L → D) ℂ)
    (R : Matrix (Fin k → D) (Fin k → D) ℂ) (S : Matrix (Fin 2 → D) (Fin 2 → D) ℂ) :
    let F := fun U : L → unitaryGroup D ℂ ↦
      cbWardEval (fun v ↦ cbWardSpin U (A v)) (fun _ ↦ R) *
        cbWardTest J (fun v ↦ cbWardSpin U (B v)) S 1
    Integrable F (cbWardHaar L D) ∧
    (∫ U, F U ∂cbWardHaar L D) = cbWardTest J (Fin.append A B)
      (unitaryTwirl (cbWardJoin R S)) (cbWardExtend (unitaryTwirl R)) := by
  intro F
  have h := And.intro
    (cbWard_integrable_test J (Fin.append A B) (cbWardJoin R S) (cbWardJoin R 1))
    (cbWard_average_test J (Fin.append A B) (cbWardJoin R S) (cbWardJoin R 1))
  simp only [cbWard_spin_append, cbWard_test_join, cbWard_twirl_join_one] at h
  rw [cbWard_join_extend] at h
  exact h

end PEPSProofs.ReadoutBorn
