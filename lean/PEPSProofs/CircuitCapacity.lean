import PEPSProofs.CircuitCertificate

/-! A lower bound on the cost of joint outputs. Free real projections preserve the
real part of a wire, so each new nonconstant real part needs a paid gate. -/

namespace PEPSProofs.Circuit

variable {Ω : Type} {Γ Δ : Set (Wire Ω)} {n : ℕ}

/-- A single set of at most `n` real-valued functions covers all outputs whose
real parts are neither constant nor already available on an input. -/
theorem Builds.capacity (h : Builds Γ n Δ) :
    ∃ S : Finset (Ω → ℝ), S.card ≤ n ∧ ∀ f ∈ Δ,
      (∃ c : ℝ, ∀ x, (f x).re = c) ∨
      (∃ g ∈ Γ, ∀ x, (f x).re = (g x).re) ∨ (fun x ↦ (f x).re) ∈ S := by
  classical
  have paid {G : Set (Wire Ω)} {k : ℕ} {g : Wire Ω} :
      ∃ S : Finset (Ω → ℝ), S.card ≤ k + 1 ∧ ∀ f ∈ ({g} : Set (Wire Ω)),
        (∃ c : ℝ, ∀ x, (f x).re = c) ∨
        (∃ a ∈ G, ∀ x, (f x).re = (a x).re) ∨ (fun x ↦ (f x).re) ∈ S := by
    refine ⟨{fun x ↦ (g x).re}, by simp, ?_⟩
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact Or.inr (Or.inr (Finset.mem_singleton_self _))
  induction h with
  | read hs => exact ⟨∅, le_rfl, fun f hf ↦ Or.inr (Or.inl ⟨f, hs hf, fun _ ↦ rfl⟩)⟩
  | const c =>
    refine ⟨∅, le_rfl, ?_⟩
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact Or.inl ⟨c.re, fun _ ↦ rfl⟩
  | add | sub | mul | div | conj | threshold => exact paid
  | @re _ _ g _ ih =>
    obtain ⟨S, hs, hS⟩ := ih
    refine ⟨S, hs, ?_⟩
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact hS g rfl
  | both _ _ ih₁ ih₂ =>
    obtain ⟨S, hs, hS⟩ := ih₁
    obtain ⟨T, ht, hT⟩ := ih₂
    refine ⟨S ∪ T, (Finset.card_union_le S T).trans (Nat.add_le_add hs ht), ?_⟩
    intro f hf
    rcases hf with hf | hf
    · exact (hS f hf).imp_right fun h ↦ h.imp_right (Finset.mem_union_left T)
    · exact (hT f hf).imp_right fun h ↦ h.imp_right (Finset.mem_union_right S)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨S, hs, hS⟩ := ih₁
    obtain ⟨T, ht, hT⟩ := ih₂
    refine ⟨S ∪ T, (Finset.card_union_le S T).trans (Nat.add_le_add hs ht), ?_⟩
    intro f hf
    rcases hT f hf with hc | ⟨g, hg | hg, eq⟩ | hmem
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨g, hg, eq⟩)
    · rcases hS g hg with ⟨c, hc⟩ | ⟨a, ha, he⟩ | hmem
      · exact Or.inl ⟨c, fun x ↦ (eq x).trans (hc x)⟩
      · exact Or.inr (Or.inl ⟨a, ha, fun x ↦ (eq x).trans (he x)⟩)
      · exact Or.inr (Or.inr (Finset.mem_union_left T ((funext eq).symm ▸ hmem)))
    · exact Or.inr (Or.inr (Finset.mem_union_right S hmem))
  | inputs _ hs ih =>
    obtain ⟨S, hn, hS⟩ := ih
    refine ⟨S, hn, ?_⟩
    intro f hf
    rcases hS f hf with hc | ⟨g, hg, he⟩ | hmem
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨g, hs hg, he⟩)
    · exact Or.inr (Or.inr hmem)
  | outputs _ hs ih =>
    obtain ⟨S, hn, hS⟩ := ih
    exact ⟨S, hn, fun f hf ↦ hS f (hs hf)⟩
  | bound _ hn ih =>
    obtain ⟨S, hs, hS⟩ := ih
    exact ⟨S, hs.trans hn, hS⟩

/-- Every nonzero translate of the identity appearing as an output must occur
in the common finite set. In particular, monotonicity alone cannot detect it. -/
private theorem shifted_outputs {Λ : Set (Wire ℝ)}
    (h : Builds {fun x : ℝ ↦ (x : ℂ)} n Λ) :
    ∃ S : Finset (ℝ → ℝ), S.card ≤ n ∧ ∀ a : ℝ, a ≠ 0 →
      (fun x : ℝ ↦ ((x + a : ℝ) : ℂ)) ∈ Λ → (fun x ↦ x + a) ∈ S := by
  obtain ⟨S, hs, hS⟩ := h.capacity
  refine ⟨S, hs, ?_⟩
  intro a ha hf
  rcases hS _ hf with ⟨c, hc⟩ | ⟨g, hg, he⟩ | hmem
  · have he : (1 : ℝ) + a = 0 + a := (hc 1).trans (hc 0).symm
    exact (one_ne_zero (add_right_cancel he)).elim
  · obtain rfl := Set.mem_singleton_iff.mp hg
    have he₀ : (0 : ℝ) + a = 0 := he 0
    exact (ha ((zero_add a).symm.trans he₀)).elim
  · exact hmem

/-- The monotone function `x + 1` cannot be returned at zero cost. -/
theorem reject_zero_shift :
    ¬ RealEval {fun x : ℝ ↦ (x : ℂ)}
      (fun x ↦ WriterT.mk (x + 1, Multiplicative.ofAdd 0)) := by
  rintro ⟨k, cost, circuit⟩
  have hk : k = 0 := (cost 0).symm
  obtain ⟨S, hs, shifts⟩ := shifted_outputs circuit
  exact (Finset.card_pos.mpr ⟨_, shifts 1 one_ne_zero rfl⟩).not_ge (hs.trans_eq hk)

/-- Each output costs one gate individually. A single shared gate cannot
supply the two distinct translates together. -/
theorem reject_one_gate_pair :
    ¬ PairEval {fun x : ℝ ↦ (x : ℂ)}
      (fun x ↦ WriterT.mk ((x + 1, x + 2), Multiplicative.ofAdd 1)) := by
  rintro ⟨k, cost, circuit⟩
  have hk : k = 1 := (cost 0).symm
  obtain ⟨S, hs, shifts⟩ := shifted_outputs circuit
  have h₁ := shifts 1 one_ne_zero (Or.inl rfl)
  have h₂ := shifts 2 two_ne_zero (Or.inr rfl)
  have h := congrFun (Finset.card_le_one_iff.mp (hs.trans_eq hk) h₁ h₂) 0
  norm_num at h

/-- Repeating the same translate really does allow one shared gate. -/
theorem shared_one_gate_pair :
    PairEval {fun x : ℝ ↦ (x : ℂ)}
      (fun x ↦ WriterT.mk ((x + 1, x + 1), Multiplicative.ofAdd 1)) := by
  refine ⟨1, fun _ ↦ rfl, ?_⟩
  change Builds {fun x : ℝ ↦ (x : ℂ)} 1
    {fun x : ℝ ↦ ((x + 1 : ℝ) : ℂ), fun x : ℝ ↦ ((x + 1 : ℝ) : ℂ)}
  rw [Set.pair_eq_singleton]
  have hx := wire (Set.mem_singleton (fun x : ℝ ↦ (x : ℂ)))
  simpa only [Complex.ofReal_add, Complex.ofReal_one] using hx.add (.const 1)

end PEPSProofs.Circuit
