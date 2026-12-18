import PEPSProofs.SignedLocalProductHorizontal
import PEPSProofs.SignedLocalProductSupport
import PEPSProofs.SignedLocalProductVertical

/-! Recovering every bit of a nonzero reference configuration. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

variable {r : ℕ} {a c : Bool} {σ : TubePhysical r} {b : TubeInput r} {q : TubeInternal r}

def wireBit (q : TubeInternal r) : Fin 2 := q (.inl (⟨2, by omega⟩, 2))

theorem wireBit_referenceInside (b : TubeInput r) (s : Fin 2) :
    wireBit (referenceInside b s) = s := by
  simp [wireBit, referenceInside]

/-- The bit leaving the left endpoint and the boundary determine the
whole supported assignment, including all physical outputs. -/
theorem reference_unique
    (h : ∀ p, referenceArray r a c p (tubeIndex p σ b q) ≠ 0) :
    q = referenceInside b (wireBit q) ∧ σ = tubeEncode r (b, wireBit q) := by
  have hh := reference_horizontal h
  have hq : q = referenceInside b (wireBit q) := by
    funext w
    rcases w with ⟨x, y⟩ | ⟨x, y⟩
    · exact hh x y
    · exact reference_vertical h hh x y
  refine ⟨hq, reference_physical_unique h ?_⟩
  intro p
  conv_lhs => arg -1; arg 4; rw [hq]
  unfold referenceArray
  rw [referenceEntry_encoded]
  split_ifs
  · rw [template_supported]; rfl
  · rw [template_supported]; rfl
  · exact one_ne_zero

end

end PEPSProofs.SignedLocalProduct
