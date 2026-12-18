import PEPSProofs.CheckerboardSevenBondCycles

/-! Pair relabeling preserves the marked edge kernel, including all sector cancellations. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical

variable (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
local notation "ρ" => wickEightPairRelabel p u
local notation "φ" => (Equiv.sumCongr ρ ρ : Equiv.Perm Wires)

theorem pairOf_relabel (j : Fin 8) : pairOf (ρ j) = p (pairOf j) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective j
  rw [finProdFinEquiv_pair, wickEightPairRelabel_apply, pairOf_index, pairOf_index]

theorem cross_relabel (P : Pattern) (j : Wires) :
    cross (P.map p.toEmbedding) (φ j) = φ (cross P j) := by
  cases j with
  | inl k | inr k =>
    by_cases h : pairOf k ∈ P <;>
      simp [cross, pairOf_relabel, h]

theorem wiring_relabel (x y : WickEightSpin) (P : Pattern) :
    wiring (MulAut.conj ρ x) (MulAut.conj ρ y) (P.map p.toEmbedding) =
      MulAut.conj φ (wiring x y P) := by
  apply Equiv.ext
  intro w
  obtain ⟨j, rfl⟩ := (φ).surjective w
  rw [MulAut.conj_apply φ, Equiv.Perm.mul_apply,
    show (φ)⁻¹ (φ j) = j from (φ).symm_apply_apply j, Equiv.Perm.mul_apply]
  change Equiv.sumCongr (MulAut.conj ρ x) (MulAut.conj ρ y).symm (cross (P.map p.toEmbedding) (φ j)) =
    φ (Equiv.sumCongr x y.symm (cross P j))
  have hi : (MulAut.conj ρ y).symm = MulAut.conj ρ y⁻¹ := (map_inv _ y).symm
  rw [cross_relabel, hi]
  cases cross P j <;> simp [MulAut.conj_apply]

theorem freeValue_relabel (D : ℕ) (x y : WickEightSpin) (P : Pattern) :
    freeValue D (MulAut.conj ρ x) (MulAut.conj ρ y) (P.map p.toEmbedding) =
      freeValue D x y P := by
  rw [freeValue, wiring_relabel, Finset.card_map, freeValue, loops, loops,
    MulAut.conj_apply, Equiv.Perm.cycleType_conj, Equiv.Perm.card_support_conj]

theorem sectorValue_relabel (D : ℕ) (x y : WickEightSpin) (I : Pattern) :
    sectorValue D (MulAut.conj ρ x) (MulAut.conj ρ y) (I.map p.toEmbedding) =
      sectorValue D x y I := by
  symm
  unfold sectorValue
  refine Finset.sum_equiv (Equiv.finsetCongr p) (fun P ↦ ?_) (fun P _ ↦ ?_)
  · simp only [Finset.mem_powerset, Equiv.finsetCongr_apply, Finset.map_subset_map]
  rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.card_map, freeValue_relabel]

theorem kernelValue_relabel (D : ℕ) (x y : WickEightSpin) :
    kernelValue D (MulAut.conj ρ x) (MulAut.conj ρ y) = kernelValue D x y := by
  symm
  unfold kernelValue
  exact Fintype.sum_equiv (Equiv.finsetCongr p) _ _ fun I ↦
    congrArg abs (sectorValue_relabel p u D x y I).symm

end PEPSProofs.ReadoutBorn.CheckerboardSeven
