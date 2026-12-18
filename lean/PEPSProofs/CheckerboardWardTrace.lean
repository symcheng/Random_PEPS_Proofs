import PEPSProofs.CheckerboardWardGraph
import PEPSProofs.FrontierHaarBoundary
import QICLean.ManyBody.Sites.RegionMatrix

/-! The local copy permutations of fd:eq:checker6purity. Remove every
fixed coordinate by a partial trace before using graph Cauchy–Schwarz. -/

open Matrix Finset ManyBody
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L V D : Type*} [Fintype L] [DecidableEq V]
  (σ : L → Equiv.Perm V)

def cbWardMoved (v : V) : Finset L := univ.filter fun l ↦ σ l v ≠ v

theorem cbWard_moved (v : V) (l : L) :
    l ∈ cbWardMoved σ v ↔ σ l v ≠ v := by
  simp [cbWardMoved]

theorem cbWard_moved_symm (v : V) (l : cbWardMoved σ v) :
    l.val ∈ cbWardMoved σ ((σ l).symm v) := by
  rw [cbWard_moved, Equiv.apply_symm_apply]
  exact fun h ↦ (cbWard_moved σ v l).mp l.property ((σ l).eq_symm_apply.mp h)

theorem cbWard_moved_apply (v : V) (l : cbWardMoved σ v) :
    l.val ∈ cbWardMoved σ (σ l v) := by
  rw [cbWard_moved, (σ l).injective.ne_iff]
  exact (cbWard_moved σ v l).mp l.property

abbrev CbWardWire := Σ v, cbWardMoved σ v

theorem cbWard_wire_ext {x y : CbWardWire σ} (h : x.1 = y.1) (hl : x.2.val = y.2.val) :
    x = y := by
  rcases x with ⟨v, i⟩
  rcases y with ⟨w, j⟩
  change v = w at h
  subst w
  exact congrArg (Sigma.mk v) (Subtype.ext hl)

def cbWardWiring : Equiv.Perm (CbWardWire σ) where
  toFun e := ⟨(σ e.2).symm e.1, e.2.val, cbWard_moved_symm σ e.1 e.2⟩
  invFun e := ⟨σ e.2 e.1, e.2.val, cbWard_moved_apply σ e.1 e.2⟩
  left_inv e := cbWard_wire_ext σ ((σ e.2).apply_symm_apply e.1) rfl
  right_inv e := cbWard_wire_ext σ ((σ e.2).symm_apply_apply e.1) rfl

theorem cbWard_wiring_loopless (e : CbWardWire σ) : (cbWardWiring σ e).1 ≠ e.1 := by
  intro h
  exact (cbWard_moved σ _ _).mp e.2.property ((σ e.2).eq_symm_apply.mp h.symm)

variable [DecidableEq L]

def cbWardGlue (x : CbWardWire σ → D)
    (y : ∀ v, ComplConfig (fun _ ↦ D) (cbWardMoved σ v)) (v : V) : L → D :=
  (cutEquiv (fun _ ↦ D) (cbWardMoved σ v)).symm ((fun i ↦ x ⟨v, i⟩), y v)

theorem cbWard_glue_wiring (x : CbWardWire σ → D)
    (y : ∀ v, ComplConfig (fun _ ↦ D) (cbWardMoved σ v)) (v : V) :
    (fun l ↦ cbWardGlue σ x y ((σ l).symm v) l) =
      (cutEquiv (fun _ ↦ D) (cbWardMoved σ v)).symm
        ((fun i ↦ x (cbWardWiring σ ⟨v, i⟩)), y v) := by
  funext l
  by_cases h : l ∈ cbWardMoved σ v
  · unfold cbWardGlue
    rw [cutEquiv_symm_apply_mem _ _ (cbWard_moved_symm σ v ⟨l, h⟩),
      cutEquiv_symm_apply_mem _ _ h]
    rfl
  · have hl : (σ l).symm v = v := ((σ l).eq_symm_apply.mpr
      (not_ne_iff.mp (mt (cbWard_moved σ v l).mpr h))).symm
    rw [hl, cbWardGlue, cutEquiv_symm_apply_not_mem _ _ h, cutEquiv_symm_apply_not_mem _ _ h]

def cbWardGlueEquiv :
    ((CbWardWire σ → D) × (∀ v, ComplConfig (fun _ ↦ D) (cbWardMoved σ v))) ≃ (V → L → D) :=
  ((Equiv.prodCongr (Equiv.piCurry (fun v (_ : cbWardMoved σ v) ↦ D)) (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow V _ _).symm).trans
    (Equiv.piCongrRight fun v ↦ (cutEquiv (fun _ ↦ D) (cbWardMoved σ v)).symm)

variable [Fintype D] [Fintype V]

def cbWardContraction (A : V → Matrix (L → D) (L → D) ℂ) : ℂ :=
  ∑ z : V → L → D, ∏ v, A v (z v) (fun l ↦ z ((σ l).symm v) l)

/-- Sum the loops on each individual copy. A leg not moved by any
of the permutations disappears from every copy, with its usual trace. -/
theorem cbWard_trace_fixed (A : V → Matrix (L → D) (L → D) ℂ) :
    cbWardContraction σ A =
      ∑ x : CbWardWire σ → D, ∏ v, regionMatrix (A v) (cbWardMoved σ v)
        (fun i ↦ x ⟨v, i⟩) (fun i ↦ x (cbWardWiring σ ⟨v, i⟩)) := by
  rw [cbWardContraction, ← (cbWardGlueEquiv (D := D) σ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [regionMatrix_apply, Fintype.prod_sum]
  refine sum_congr rfl fun y _ ↦ prod_congr rfl fun v _ ↦ ?_
  change A v (cbWardGlue σ x y v) (fun l ↦ cbWardGlue σ x y ((σ l).symm v) l) = _
  rw [cbWard_glue_wiring]
  rfl

theorem cbWard_contraction_bound [Nonempty D] (A : V → Matrix (L → D) (L → D) ℂ) :
    ‖cbWardContraction σ A‖ ≤ ∏ v, ‖regionMatrix (A v) (cbWardMoved σ v)‖ := by
  rw [cbWard_trace_fixed]
  exact cbWard_graph_cs _ (cbWard_wiring_loopless σ)
    (fun v ↦ regionMatrix (A v) (cbWardMoved σ v))

theorem cbWard_subtrace_zero (M : Matrix (L → D) (L → D) ℂ)
    {R S : Finset L} (h : R ⊆ S) (hz : regionMatrix M S = 0) : regionMatrix M R = 0 := by
  have ht : regionMatrix M (R ∪ (S \ R)) = 0 := by
    rw [Finset.union_sdiff_of_subset h, hz]
  rw [← partialTraceRight_regionMatrix_union (fun _ ↦ D) M R (S \ R)
    Finset.disjoint_sdiff, ht]
  ext
  simp [Matrix.partialTraceRight_apply]

/-- A signal copy with zero partial trace on leg `l` kills every term
whose permutation on that leg fixes the copy. -/
theorem cbWard_fixed_zero (A : V → Matrix (L → D) (L → D) ℂ)
    {v : V} {l : L} (hf : σ l v = v)
    (hz : regionMatrix (A v) ({l}ᶜ : Finset L) = 0) :
    cbWardContraction σ A = 0 := by
  have hs : cbWardMoved σ v ⊆ ({l}ᶜ : Finset L) := by
    intro i hi
    simp only [mem_compl, mem_singleton]
    rintro rfl
    exact (cbWard_moved σ v i).mp hi hf
  rw [cbWard_trace_fixed]
  refine sum_eq_zero fun x _ ↦ prod_eq_zero (mem_univ v) ?_
  rw [cbWard_subtrace_zero _ hs hz]
  rfl

theorem cbWard_density_norm [DecidableEq D] {M : Matrix (L → D) (L → D) ℂ}
    (hM : M.PosSemidef) (ht : M.trace = 1) (R : Finset L) :
    ‖regionMatrix M R‖ ≤ 1 := by
  have h := FrontierHaar.frobenius_sq_le_one_of_density _
    (regionMatrix_posSemidef (fun _ ↦ D) hM R) (by rw [trace_regionMatrix, ht])
  nlinarith

/-- The two signal copies can have a nontrivial marginal on the
selected legs. Every other copy need only be a density matrix. -/
theorem cbWard_two_signal [Nonempty D] [DecidableEq D]
    (A : V → Matrix (L → D) (L → D) ℂ) (a b : V) (hab : a ≠ b)
    (he : A a = A b) (J : Finset L)
    (hd : ∀ v, v ≠ a → v ≠ b → (A v).PosSemidef ∧ (A v).trace = 1)
    (hs : ∀ v, v = a ∨ v = b → cbWardMoved σ v = J) :
    ‖cbWardContraction σ A‖ ≤ ‖regionMatrix (A a) J‖ ^ 2 := by
  refine (cbWard_contraction_bound σ A).trans ?_
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ _ hb,
    hs a (.inl rfl), hs b (.inr rfl), ← he, ← mul_assoc, sq]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun v hv ↦ ?_
  obtain ⟨hp, ht⟩ := hd v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
  exact cbWard_density_norm hp ht _

end PEPSProofs.ReadoutBorn
