import PEPSProofs.SignedLocalProductRectangle

/-! Linear support constraints of the reference tensors. The nonzero
weights need not agree, but two supported bit patterns have a supported
difference. This will control the number of assignments when a subset
of the site constraints is removed. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

variable {r : ℕ}

/-- When a bit is pinned or copied, taking differences preserves the rule. -/
theorem routedIndex_sub (r x y : ℕ) (i j : TubeIndex) :
    routedIndex r x y (i - j) = routedIndex r x y i - routedIndex r x y j := by
  rcases i with ⟨p, u, e, d, w⟩
  rcases j with ⟨p', u', e', d', w'⟩
  simp only [routedIndex, Prod.mk_sub_mk]
  split_ifs <;> simp

theorem template_supported (side a : Bool) (i : TubeIndex) :
    template side a i ≠ 0 ↔ i = wireIndex side i.1 := by
  have he (s : Fin 2) : template side a (wireIndex side s) ≠ 0 := by
    fin_cases s <;> cases side <;> cases a <;> norm_num [template, wireIndex]
  constructor
  · intro h
    by_cases h₀ : i = wireIndex side 0
    · rw [h₀]; cases side <;> rfl
    by_cases h₁ : i = wireIndex side 1
    · rw [h₁]; cases side <;> rfl
    exact False.elim (h (by simp [template, h₀, h₁]))
  · intro hi
    exact hi.symm ▸ he i.1

theorem referenceEntry_sub (r x y : ℕ) (a c : Bool) (i j : TubeIndex)
    (hi : referenceEntry r x y a c i ≠ 0) (hj : referenceEntry r x y a c j ≠ 0) :
    referenceEntry r x y a c (i - j) ≠ 0 := by
  have hw (side : Bool) (s t : Fin 2) :
      wireIndex side (s - t) = wireIndex side s - wireIndex side t := by
    cases side <;> simp [wireIndex]
  unfold referenceEntry at *
  split_ifs at hi hj ⊢
  · rw [template_supported] at hi hj ⊢
    exact (congrArg₂ (· - ·) hi hj).trans (hw true _ _).symm
  · rw [template_supported] at hi hj ⊢
    exact (congrArg₂ (· - ·) hi hj).trans (hw false _ _).symm
  all_goals first | exact one_ne_zero | contradiction | (rw [routedIndex_sub] at *; grind)

theorem referenceEntry_zero (r x y : ℕ) (a c : Bool) :
    referenceEntry r x y a c 0 ≠ 0 := by
  have h : routedIndex r x y 0 = 0 := by simpa using routedIndex_sub r x y 0 0
  unfold referenceEntry
  split_ifs <;> first | exact one_ne_zero | (rw [template_supported]; rfl) | exact False.elim (by grind)

theorem tubeIndex_sub (p : TubePos r) (σ σ' : TubePhysical r) (b b' : TubeInput r)
    (q q' : TubeInternal r) :
    tubeIndex p (σ - σ') (b - b') (q - q') = tubeIndex p σ b q - tubeIndex p σ' b' q' := by
  have h (j : TubeBond r) : Sum.elim (b - b') (q - q') j =
      Sum.elim b q j - Sum.elim b' q' j := by cases j <;> rfl
  simp only [tubeIndex, h, Pi.sub_apply, Prod.mk_sub_mk]

/-- With all virtual labels pinned to zero, every supported physical bit is zero. -/
theorem referenceEntry_pinned (r x y : ℕ) (a c : Bool) (s : Fin 2)
    (hs : referenceEntry r x y a c (s, 0, 0, 0, 0) ≠ 0) : s = 0 := by
  have h : routedIndex r x y (s, 0, 0, 0, 0) = 0 := by
    change routedIndex r x y (0 - 0) = 0
    rw [routedIndex_sub, sub_self]
  unfold referenceEntry at hs
  split at hs
  · rw [template_supported] at hs
    exact (congrArg (fun i : TubeIndex ↦ i.2.2.1) hs).symm
  · split at hs
    · rw [template_supported] at hs
      exact (congrArg (fun i : TubeIndex ↦ i.2.2.2.2) hs).symm
    · simp only [h, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
      exact congrArg Prod.fst hs

theorem reference_physical_unique {a c : Bool} {σ σ' : TubePhysical r}
    {b : TubeInput r} {q : TubeInternal r}
    (h : ∀ p, referenceArray r a c p (tubeIndex p σ b q) ≠ 0)
    (h' : ∀ p, referenceArray r a c p (tubeIndex p σ' b q) ≠ 0) :
    σ = σ' := by
  funext p
  have hs := referenceEntry_sub r p.1 p.2 a c _ _ (h p) (h' p)
  have he : tubeIndex p σ b q - tubeIndex p σ' b q = (σ p - σ' p, 0, 0, 0, 0) := by
    simp only [tubeIndex, Prod.mk_sub_mk, sub_self]
    rfl
  rw [he] at hs
  exact sub_eq_zero.mp (referenceEntry_pinned _ _ _ _ _ _ hs)

end

end PEPSProofs.SignedLocalProduct
