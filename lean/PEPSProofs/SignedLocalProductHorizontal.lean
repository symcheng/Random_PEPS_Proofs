import PEPSProofs.SignedLocalProductEncoding

/-! Horizontal bonds in a nonzero summand of the reference contraction
in `app:separatortubes`. We use zero-based coordinates. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

variable {r : ℕ} {a c : Bool} {σ : TubePhysical r} {b : TubeInput r} {q : TubeInternal r}

/-- Starting just to the right of the left endpoint, the intervening
sites copy the same bit from west to east. -/
private theorem reference_wire_constant
    (h : ∀ p, referenceArray r a c p (tubeIndex p σ b q) ≠ 0)
    (x : Fin (2 * r + 5)) (hl : 2 ≤ x.val) (hr : x.val < 2 * r + 3) :
    q (.inl (x, 2)) = q (.inl (⟨2, by omega⟩, 2)) := by
  obtain ⟨x, hx⟩ := x
  simp only at hl hr
  induction x, hl using Nat.le_induction with
  | base => rfl
  | succ x hl ih =>
    have hp := h (⟨x + 1, by omega⟩, 2)
    simp [referenceArray, tubeIndex, tubeLeg, show x + 1 < 2 * r + 5 by omega,
      referenceEntry_wire (r := r) (x := x + 1) (by omega) hr] at hp
    exact hp.2.2.1.trans (ih (by omega) (by omega))

/-- Away from the outermost two bonds of each row, only the middle
wire may have a nonzero east leg. This includes the pinned east leg
of the right endpoint. -/
private theorem reference_east_pinned {x y : ℕ} {p u e d w : Fin 2}
    (h : referenceEntry r x y a c (p, u, e, d, w) ≠ 0)
    (h0 : x ≠ 0) (h4 : x ≠ 2 * r + 4) (hx : x < 2 * r + 5)
    (hw : ¬ (2 ≤ x ∧ x < 2 * r + 3 ∧ y = 2)) : e = 0 := by
  have hl : (x, y) ≠ (2, 2) := by
    simp only [ne_eq, Prod.mk.injEq]
    omega
  simp only [referenceEntry, ite_eq_right hl] at h
  split at h
  · by_contra hn
    simp [template, wireIndex, hn] at h
  · have he : (p, u, e, d, w) = routedIndex r x y (p, u, e, d, w) := by simpa using h
    have hi : ¬ (2 < x ∧ x < 2 * r + 6 - 3 ∧ y = 2) := by omega
    simp only [routedIndex, ite_eq_right h0, ite_eq_right h4,
      ite_eq_right hx.ne, ite_eq_right hi] at he
    split_ifs at he <;> exact congrArg (fun i : TubeIndex ↦ i.2.2.1) he

/-- Once the first wire bit is read, every horizontal internal bond
is fixed. At either side of the tube we read the outermost site, so
the two turns at the right are followed from east to west. -/
theorem reference_horizontal
    (h : ∀ p, referenceArray r a c p (tubeIndex p σ b q) ≠ 0)
    (x : Fin (2 * r + 5)) (y : Fin 5) :
    q (.inl (x, y)) = referenceInside b (q (.inl (⟨2, by omega⟩, 2))) (.inl (x, y)) := by
  by_cases side : x.val = 0 ∨ x.val = 2 * r + 4
  · obtain ⟨x, hx⟩ := x
    simp only at side
    rcases side with rfl | rfl
    · have hp := h (0, y)
      fin_cases y <;>
        simp [referenceInside, referenceArray, referenceEntry, tubeIndex, tubeLeg,
          routedIndex] at hp ⊢ <;> tauto
    · have hp := h (Fin.last _, y)
      fin_cases y <;>
        simp +arith [referenceInside, referenceArray, referenceEntry, tubeIndex, tubeLeg,
          routedIndex] at hp ⊢ <;> tauto
  simp only [referenceInside, side, false_and, ↓reduceIte]
  split
  next hw =>
    have hy : y = 2 := Fin.ext hw.2.2
    subst y
    exact reference_wire_constant h x hw.1 hw.2.1
  next hw =>
    obtain ⟨h0, h4⟩ := not_or.mp side
    simpa [tubeIndex, tubeLeg] using
      reference_east_pinned (h (x.castSucc, y)) h0 h4 x.isLt hw

end

end PEPSProofs.SignedLocalProduct
