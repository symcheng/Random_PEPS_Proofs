import PEPSProofs.CheckerboardSevenBondKernel

/-! An initial two-column charge for an open chain. The same initial law works for every support. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

variable {h : ℕ} (p : StripKernel h)

def maskedEnd (p : StripKernel h) (c : Bool) (a b : Observation h) (x : Column h) :=
  if x ∈ compatibleSet a then endWeight p c x b else 0

def initialMass (p : StripKernel h) (c : Bool) (a b : Observation h) :=
  ∑ x, p.prob c 0 x * maskedEnd p c a b x

theorem initialMass_pos (c : Bool) (a b : Observation h) : 0 < initialMass p c a b := by
  obtain ⟨x, hx⟩ := compatible_nonempty a
  refine Finset.sum_pos' (fun y _ ↦ mul_nonneg (p.pos c 0 y).le ?_)
    ⟨x, Finset.mem_univ x, mul_pos (p.pos c 0 x) ?_⟩
  · unfold maskedEnd
    split
    · exact (endWeight_pos p _ _ _).le
    · exact le_rfl
  · simpa [maskedEnd, hx] using endWeight_pos p c x b

theorem initialMass_free (c : Bool) :
    initialMass p c (fun _ ↦ 2) (fun _ ↦ 2) = 1 := by
  simp [initialMass, maskedEnd, free_compatible, endWeight_free, p.total]

structure KernelBudget (p : StripKernel h) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  floor : ∀ c w, -K ≤ stripLog p c w
  start : ∀ c a b, Real.exp (-K) ≤ initialMass p c a b

theorem exists_budget : ∃ K, KernelBudget p K := by
  obtain ⟨u, hu⟩ := (Set.finite_range
    (fun z : Bool × ReadoutEightWindow ↦ -stripLog p z.1 z.2)).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range (fun z : Bool × Observation h × Observation h ↦
    -Real.log (initialMass p z.1 z.2.1 z.2.2))).bddAbove
  refine ⟨max 0 (max u v), le_max_left _ _, fun c w ↦ ?_, fun c a b ↦ ?_⟩
  · exact neg_le.mp ((hu (Set.mem_range_self (c, w))).trans
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · rw [← Real.exp_log (initialMass_pos p c a b), Real.exp_le_exp]
    exact neg_le.mp ((hv (Set.mem_range_self (c, a, b))).trans
      (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem KernelBudget.mono {q : StripKernel h} {K M : ℝ} (hb : KernelBudget q K)
    (hk : K ≤ M) : KernelBudget q M :=
  ⟨hb.nonneg.trans hk, fun c w ↦ (neg_le_neg hk).trans (hb.floor c w),
    fun c a b ↦ (Real.exp_le_exp.mpr (neg_le_neg hk)).trans (hb.start c a b)⟩

variable {I : Type*} (A : I → ℕ → Observation h) (w : I → ℕ → ReadoutEightWindow)
  (c : ℕ → Bool) (hc : ∀ k, c (k+1) = !(c k))
  (ha : ∀ i k (j : Fin 3), observe h (w i k) j = A i (k + j.val))

include hc ha in
theorem chain_transfer :
    Transfer (fun i k ↦ compatibleSet (A i k)) (fun k ↦ p.prob (c k))
      (fun i k ↦ maskedEnd p (c k) (A i k) (A i (k+1)))
      (fun i k ↦ h * stripLog p (c k) (w i k)) := by
  refine ⟨fun k x y ↦ (p.pos _ _ _).le, fun k x ↦ p.total _ _,
    fun i k x ↦ ?_, fun i k x hx ↦ ite_eq_right hx, fun i k x hx ↦ ?_⟩
  · unfold maskedEnd
    split
    · exact endWeight_le p _ _ _
    · exact zero_le_one
  · rw [stripLog_exp, ha, ha, ha, hc]
    simp only [maskedEnd, ite_eq_left hx, mul_ite, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact end_transfer p _ _ _ _ hx

include hc ha in
theorem realize_strip [Fintype I] {K : ℝ} (hb : KernelBudget p K)
    (active : I → Prop) (hf : ∀ i, ¬ active i → w i 0 = fun _ ↦ 2) (t : ℕ) :
    Realizable (follows (fun i k ↦ compatibleSet (A i k)) 0 t)
      (fun i ↦ (if active i then -K else 0) +
        ∑ k ∈ Finset.range t, h * stripLog p (c k) (w i k)) := by
  apply realize_chain (chain_transfer p A w c hc ha) t (p.prob (c 0) 0)
    (fun x ↦ (p.pos _ _ _).le) (p.total _ _)
  intro i
  change Real.exp _ ≤ initialMass p (c 0) (A i 0) (A i 1)
  split
  · exact hb.start _ _ _
  · rename_i hi
    have h0 := ha i 0 0
    have h1 := ha i 0 1
    rw [hf i hi] at h0 h1
    rw [show A i 0 = (fun _ ↦ 2) from h0.symm, show A i 1 = (fun _ ↦ 2) from h1.symm,
      initialMass_free, Real.exp_zero]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
