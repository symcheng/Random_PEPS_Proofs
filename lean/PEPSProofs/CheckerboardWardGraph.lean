import Mathlib.Data.Finset.Update
import Mathlib.Analysis.Real.Sqrt
import QICLean.Analysis.RectangularTraceNormTruncation

/-! Graph Cauchy–Schwarz for fd:eq:checker6purity. An edge is a summed
coordinate. It joins two distinct copies after fixed positions have
been traced out. Parallel edges are allowed. -/

open Matrix Finset Function
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {E V D : Type*} [DecidableEq E] [Fintype D]

/-- Sum only the coordinates in `s`, leaving the others at `x`. -/
def cbWardPart (s : Finset E) (x : E → D) (f : (E → D) → ℝ) : ℝ :=
  ∑ y : s → D, f (updateFinset x s y)

theorem cbWard_part_insert (s : Finset E) (e : E) (he : e ∉ s)
    (x : E → D) (f : (E → D) → ℝ) :
    cbWardPart (insert e s) x f = ∑ i, cbWardPart s (update x e i) f := by
  have h : Disjoint ({e} : Finset E) s := disjoint_singleton_left.mpr he
  rw [← singleton_union, cbWardPart, ← (Equiv.piFinsetUnion (fun _ : E ↦ D) h).sum_comp,
    Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.funUnique _ D) _ _ fun y ↦ ?_
  unfold cbWardPart
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← updateFinset_updateFinset h, updateFinset_singleton]
  rfl

theorem cbWard_part_off {S : Set E} {f : (E → D) → ℝ} (hf : DependsOn f S)
    (s : Finset E) (x : E → D) {e : E} (he : e ∉ S) (i : D) :
    cbWardPart s (update x e i) f = cbWardPart s x f := by
  refine sum_congr rfl fun y _ ↦ hf.updateFinset y fun j hj ↦ ?_
  exact update_of_ne (by rintro rfl; exact he hj.1) _ _

theorem cbWard_part_univ [Fintype E] (x : E → D) (f : (E → D) → ℝ) :
    cbWardPart univ x f = ∑ y, f y := by
  let u : (univ : Finset E) ≃ E := ⟨Subtype.val, fun i ↦ ⟨i, mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv (u.arrowCongr (Equiv.refl D)) _ _ fun y ↦ by
    rw [updateFinset_univ]
    rfl

variable [Fintype V] [DecidableEq V]

/-- A single edge uses Cauchy–Schwarz on its endpoints. The remaining
factors are constant in that summation. -/
theorem cbWard_edge_cs (a b : V) (hab : a ≠ b) (f : V → D → ℝ) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v)
    (hon : ∀ v, v = a ∨ v = b → ∑ i, f v i ^ 2 = g v ^ 2)
    (hoff : ∀ v, v ≠ a → v ≠ b → ∀ i, f v i = g v) :
    (∑ i, ∏ v, f v i) ≤ ∏ v, g v := by
  let t := (univ.erase a).erase b
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hprod (i : D) : (∏ v, f v i) = f a i * f b i * ∏ v ∈ t, g v := by
    rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ _ hb, mul_assoc]
    congr 2
    exact prod_congr rfl fun v hv ↦ hoff v (mem_erase.mp (mem_erase.mp hv).2).1
      (mem_erase.mp hv).1 i
  simp_rw [hprod]
  rw [← Finset.sum_mul, ← mul_prod_erase _ g (mem_univ a), ← mul_prod_erase _ g hb,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun v _ ↦ hg v)
  simpa only [hon _ (.inl rfl), hon _ (.inr rfl), Real.sqrt_sq (hg _)] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (f a) (f b)

/-- Each factor accumulates squared entries precisely over its incident
edges already summed. In particular no ambient dimension factor is lost. -/
theorem cbWard_partial_cs (S : V → Finset E)
    (hp : ∀ e, ∃ a b : V, a ≠ b ∧ ∀ v, e ∈ S v ↔ v = a ∨ v = b)
    (f : V → (E → D) → ℝ) (hf : ∀ v x, 0 ≤ f v x)
    (hS : ∀ v, DependsOn (f v) (S v : Set E)) (s : Finset E) (x : E → D) :
    cbWardPart s x (fun y ↦ ∏ v, f v y) ≤
      ∏ v, √(cbWardPart (s ∩ S v) x fun y ↦ f v y ^ 2) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.empty_inter]
    simp [cbWardPart, Real.sqrt_sq (hf _ _)]
  | @insert e s he ih =>
    obtain ⟨a, b, hab, hv⟩ := hp e
    rw [cbWard_part_insert _ _ he]
    refine (sum_le_sum fun i _ ↦ ih (update x e i)).trans ?_
    refine cbWard_edge_cs a b hab _ _ (fun _ ↦ Real.sqrt_nonneg _) ?_ ?_
    · intro v h
      have hv' := (hv v).mpr h
      have hset : insert e s ∩ S v = insert e (s ∩ S v) := by ext; simp; grind
      have hsq (t : Finset E) (z : E → D) :
          (√(cbWardPart t z fun y ↦ f v y ^ 2)) ^ 2 = cbWardPart t z fun y ↦ f v y ^ 2 :=
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp only [hsq]
      rw [hset, cbWard_part_insert _ _ (show e ∉ s ∩ S v by simp [he])]
    · intro v ha hb i
      have hv' : e ∉ S v := by simp [hv, ha, hb]
      have hset : insert e s ∩ S v = s ∩ S v := by ext; simp; grind
      rw [hset, cbWard_part_off (S := (S v : Set E))
        (fun y z h ↦ congrArg (· ^ 2) (hS v h)) _ _ hv']

variable {B : V → Type*} [∀ v, Fintype (B v)]
  (π : Equiv.Perm (Σ v, B v))

def cbWardIncident (v : V) : Finset (Σ v, B v) :=
  univ.filter fun e ↦ v = e.1 ∨ v = (π.symm e).1

theorem cbWard_incident_left (v : V) (i : B v) :
    Sigma.mk v i ∈ cbWardIncident π v := by
  simp [cbWardIncident]

theorem cbWard_incident_right (v : V) (i : B v) :
    π ⟨v, i⟩ ∈ cbWardIncident π v := by
  simp [cbWardIncident]

def cbWardEnds (v : V) : B v ⊕ B v → cbWardIncident π v :=
  Sum.elim (fun i ↦ ⟨⟨v, i⟩, cbWard_incident_left π v i⟩)
    (fun i ↦ ⟨π ⟨v, i⟩, cbWard_incident_right π v i⟩)

theorem cbWard_ends_bijective (hπ : ∀ e, (π e).1 ≠ e.1) (v : V) :
    Bijective (cbWardEnds π v) := by
  constructor
  · rintro (i | i) (j | j) h
    all_goals have hh := congrArg Subtype.val h
    all_goals simp only [cbWardEnds, Sum.elim_inl, Sum.elim_inr] at hh
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
    · exact False.elim (hπ ⟨v, j⟩ (by rw [← hh]))
    · exact False.elim (hπ ⟨v, i⟩ (by rw [hh]))
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp (π.injective hh)).2)
  · rintro ⟨e, he⟩
    rcases (mem_filter.mp he).2 with rfl | rfl
    · exact ⟨.inl e.2, rfl⟩
    · exact ⟨.inr (π.symm e).2, Subtype.ext (π.apply_symm_apply e)⟩

variable [∀ v, DecidableEq (B v)]

theorem cbWard_incident_sq (hπ : ∀ e, (π e).1 ≠ e.1) (v : V)
    (M : Matrix (B v → D) (B v → D) ℂ) (x : (Σ v, B v) → D) :
    (cbWardPart (cbWardIncident π v) x fun y ↦
      ‖M (fun i ↦ y ⟨v, i⟩) (fun i ↦ y (π ⟨v, i⟩))‖ ^ 2) = ‖M‖ ^ 2 := by
  let e := Equiv.ofBijective _ (cbWard_ends_bijective π hπ v)
  let w := (e.symm.arrowCongr (Equiv.refl D)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [Matrix.frobenius_norm_sq_eq_sum, cbWardPart,
    ← Fintype.sum_prod_type (fun z : (B v → D) × (B v → D) ↦ ‖M z.1 z.2‖ ^ 2)]
  refine Fintype.sum_equiv w _ _ fun y ↦ ?_
  simp only [updateFinset, cbWard_incident_left, cbWard_incident_right, ↓reduceDIte]
  rfl

/-- A loop-free permutation of the indices of a family of matrices
contracts them with norm at most the product of their Hilbert–Schmidt norms. -/
theorem cbWard_graph_cs [Nonempty D] (hπ : ∀ e, (π e).1 ≠ e.1)
    (M : ∀ v, Matrix (B v → D) (B v → D) ℂ) :
    ‖∑ x : (Σ v, B v) → D, ∏ v, M v (fun i ↦ x ⟨v, i⟩) (fun i ↦ x (π ⟨v, i⟩))‖ ≤
      ∏ v, ‖M v‖ := by
  let f (v : V) (x : (Σ v, B v) → D) :=
    ‖M v (fun i ↦ x ⟨v, i⟩) (fun i ↦ x (π ⟨v, i⟩))‖
  have hp (e : Σ v, B v) : ∃ a b : V, a ≠ b ∧ ∀ v, e ∈ cbWardIncident π v ↔ v = a ∨ v = b := by
    refine ⟨e.1, (π.symm e).1, ?_, fun v ↦ by simp [cbWardIncident]⟩
    simpa using hπ (π.symm e)
  have hs (v : V) : DependsOn (f v) (cbWardIncident π v : Set (Σ v, B v)) := by
    intro x y h
    unfold f
    rw [show (fun i : B v ↦ x ⟨v, i⟩) = (fun i ↦ y ⟨v, i⟩) from
          funext fun i ↦ h _ (cbWard_incident_left π v i),
        show (fun i : B v ↦ x (π ⟨v, i⟩)) = (fun i ↦ y (π ⟨v, i⟩)) from
          funext fun i ↦ h _ (cbWard_incident_right π v i)]
  obtain ⟨d⟩ := ‹Nonempty D›
  have h := cbWard_partial_cs _ hp f (fun _ _ ↦ norm_nonneg _) hs univ (fun _ ↦ d)
  rw [cbWard_part_univ] at h
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_prod]
  simpa only [univ_inter, f, cbWard_incident_sq π hπ, Real.sqrt_sq (norm_nonneg _)] using h

end PEPSProofs.ReadoutBorn
