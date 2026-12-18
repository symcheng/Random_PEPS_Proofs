import PEPSProofs.ArithmeticCircuit

/-! Certificates for the value and counter returned by a TNLean computation.
One fixed circuit works for every tensor input, with the actual reported
counter as a budget. Joint outputs share a single budget. -/

namespace PEPSProofs.Circuit

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

variable {Ω : Type} {Γ Δ : Set (Wire Ω)} {n m : ℕ}

/-- One circuit computes the actual returned value for every input.
The counter is input independent. -/
def RealEval (Γ : Set (Wire Ω)) (E : Ω → Arithmetic ℝ) : Prop :=
  ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧
    Builds Γ k {fun x ↦ ((E x).run.1 : ℂ)}

/-- Both returned coordinates must be available on the same circuit. -/
def PairEval (Γ : Set (Wire Ω)) (E : Ω → Arithmetic (ℝ × ℝ)) : Prop :=
  ∃ k : ℕ, (∀ x, (E x).run.2.toAdd = k) ∧
    Builds Γ k {fun x ↦ ((E x).run.1.1 : ℂ), fun x ↦ ((E x).run.1.2 : ℂ)}

/-- A zero-budget derivation preserves the ordering of real parts on
any two inputs. In particular it cannot conceal an arbitrary function
inside a constant-time return. -/
theorem Builds.zero_re_mono (h : Builds Γ n Δ) (hn : n = 0) (x y : Ω)
    (hΓ : ∀ f ∈ Γ, (f x).re ≤ (f y).re) :
    ∀ f ∈ Δ, (f x).re ≤ (f y).re := by
  induction h with
  | read h => exact fun f hf ↦ hΓ f (h hf)
  | const c =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact le_rfl
  | add | sub | mul | div | conj | threshold => omega
  | @re _ _ g _ ih =>
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    simpa only [Complex.ofReal_re] using ih hn hΓ g rfl
  | both _ _ ih₁ ih₂ =>
    intro f hf
    exact hf.elim (ih₁ (by omega) hΓ f) (ih₂ (by omega) hΓ f)
  | seq _ _ ih₁ ih₂ =>
    apply ih₂ (by omega)
    intro f hf
    exact hf.elim (hΓ f) (ih₁ (by omega) hΓ f)
  | inputs _ hs ih => exact ih hn (fun f hf ↦ hΓ f (hs hf))
  | outputs _ hs ih => exact fun f hf ↦ ih hn hΓ f (hs hf)
  | bound _ _ ih => exact ih (by omega) hΓ

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

/-- Raw coordinates do not need arithmetic gates. -/
theorem input (v s i) : Cost (rows (L := L) (D := D) (p := p)) 0 (fun T ↦ T v s i) := by
  exact wire ⟨v, s, i, rfl⟩

private theorem zero_norm :
    graphSquaredNorm (fun _ _ _ ↦ (0 : ℂ) : SquareTorusRows L D p) = 0 := by
  classical
  simp [graphSquaredNorm, TNLean.PEPS.stateCoeff, siteRowsTensor, NeZero.ne L]

private theorem minus_one_norm (hD : D ≠ 0) (hp : p ≠ 0) :
    0 < graphSquaredNorm (fun _ _ _ ↦ (-1 : ℂ) : SquareTorusRows L D p) := by
  classical
  let _ : NeZero p := ⟨hp⟩
  let _ : NeZero D := ⟨hD⟩
  let A : SquareTorusRows L D p := fun _ _ _ ↦ -1
  let _ : Nonempty (TNLean.PEPS.VirtualConfig (siteRowsTensor A)) := ⟨fun _ ↦ (0 : Fin D)⟩
  change 0 < ∑ σ, Complex.normSq (TNLean.PEPS.stateCoeff (siteRowsTensor A) σ)
  refine Finset.sum_pos (fun σ _ ↦ Complex.normSq_pos.mpr ?_) Finset.univ_nonempty
  rw [TNLean.PEPS.stateCoeff]
  change (∑ _ : TNLean.PEPS.VirtualConfig (siteRowsTensor A),
    ∏ _ : TNLean.PEPS.TorusVertex L L, (-1 : ℂ)) ≠ 0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num)

/-- The former exact-norm, zero-counter witness violates the circuit invariant.
This holds for every positive bond and physical dimension. -/
theorem reject_zero_norm (hD : D ≠ 0) (hp : p ≠ 0) :
    ¬ RealEval rows (fun T : SquareTorusRows L D p ↦
      WriterT.mk (graphSquaredNorm T, Multiplicative.ofAdd 0)) := by
  rintro ⟨k, cost, circuit⟩
  let x : SquareTorusRows L D p := fun _ _ _ ↦ -1
  let y : SquareTorusRows L D p := fun _ _ _ ↦ 0
  have hk : k = 0 := (cost y).symm
  have mono : ∀ f ∈ rows, (f x).re ≤ (f y).re := by
    rintro f ⟨v, s, i, rfl⟩
    simp [x, y]
  have h := circuit.zero_re_mono hk x y mono _ (Set.mem_singleton _)
  change (graphSquaredNorm x : ℂ).re ≤ (graphSquaredNorm y : ℂ).re at h
  rw [Complex.ofReal_re, Complex.ofReal_re, show graphSquaredNorm y = 0 from zero_norm] at h
  exact (minus_one_norm hD hp).not_ge h

end PEPSProofs.Circuit
