import PEPSProofs.SignedLocalProductEncoding

/-! Uniqueness of the internal vertical bits in the reference tube of
`app:separatortubes`. -/

namespace PEPSProofs.SignedLocalProduct

/-- Read each vertical bond at the end farther from the middle row. Its
value is pinned to zero unless a horizontal side bit turns inwards. -/
theorem reference_vertical {r : ℕ} {a c : Bool} {σ : TubePhysical r} {b : TubeInput r}
    {q : TubeInternal r} (h : ∀ p, referenceArray r a c p (tubeIndex p σ b q) ≠ 0)
    (hh : ∀ (x : Fin (2 * r + 5)) (y : Fin 5), q (.inl (x, y)) =
      referenceInside b (q (.inl (⟨2, by omega⟩, 2))) (.inl (x, y)))
    (x : Fin (2 * r + 6)) (y : Fin 4) :
    q (.inr (x, y)) = referenceInside b (q (.inl (⟨2, by omega⟩, 2))) (.inr (x, y)) := by
  let z : Fin 5 := if y.val < 2 then y.castSucc else y.succ
  let leg (i : TubeIndex) := if y.val < 2 then i.2.1 else i.2.2.2.1
  have hz : z.val ≠ 2 := by fin_cases y <;> decide
  have hi : tubeIndex (x, z) σ b q = routedIndex r x z (tubeIndex (x, z) σ b q) := by
    simpa [referenceArray, referenceEntry, hz] using h (x, z)
  calc
    _ = leg (tubeIndex (x, z) σ b q) := by fin_cases y <;> rfl
    _ = leg (routedIndex r x z (tubeIndex (x, z) σ b q)) := congrArg leg hi
    _ = _ := by
      obtain ⟨x, hx⟩ := x
      by_cases ht : x = 1 ∨ x = 2 * r + 4
      · rcases ht with rfl | rfl <;> fin_cases y <;>
          simp +arith [z, leg, routedIndex, tubeIndex, tubeLeg, hh, referenceInside]
      have hl : x ≠ 1 := by omega
      have hr : x ≠ 2 * r + 4 := by omega
      fin_cases y <;> simp [z, leg, routedIndex, referenceInside, hl, hr] <;>
        split_ifs <;> rfl

end PEPSProofs.SignedLocalProduct
