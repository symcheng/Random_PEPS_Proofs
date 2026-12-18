import PEPSProofs.CheckerboardSevenGraphPairInitial

/-! Conditional budgets for a dimer alone or sending to the final singleton. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenDimerCertificate (dimerBlock)
open SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem shared_dimer {C A H : Finset TV} {x y : TV} {i j : Fin 3}
    (ht : C ⊆ A) (hW : A \ C = {y} ∪ {x}) (ha : (Γ).Adj y x)
    (hi : supportDegree Γ C x = i.val + 1) (hj : supportDegree Γ C y = j.val + 1)
    (q : H → Fin 2) (hw : y ∉ H) (U : Finset TV) :
    Shared H q U C A (ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) 0 : ℝ))
      (ENNReal.ofReal (tracedTarget (dimerBlock i j) 0 : ℝ)) := by
  apply shared_active ht
  exact active_pair_two hW ha hi hj (history H q) (by simp [history, hw])

theorem shared_pair_dark {C A H : Finset TV} {x y v : TV} {i j l : Fin 3}
    (ht : C ⊆ A) (hW : A \ C = ({y} ∪ {x}) ∪ {v}) (hx : v ≠ x)
    (ha : (Γ).Adj y x) (hv : (Γ).Adj y v)
    (hi : supportDegree Γ ({v} ∪ C) x = i.val + 1)
    (hj : supportDegree Γ ({v} ∪ C) y = j.val + 1)
    (hl : supportDegree Γ C v = l.val + 2) (hk : 1 ≤ CheckerboardSevenBlock.capacity (.inl l))
    (q : H → Fin 2) (hw : y ∉ H) (U : Finset TV) :
    Shared H q U C A
      (ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock i j) 0 : ℝ) *
        ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl l) 1 : ℝ))
      (ENNReal.ofReal (tracedTarget (dimerBlock i j) 0 : ℝ) *
        ENNReal.ofReal (tracedTarget (.inl l) 1 : ℝ)) := by
  have hn : v ∉ ({y} ∪ {x} : Finset TV) := by simp [hx, hv.ne.symm]
  have hd : Disjoint ({y} ∪ {x} : Finset TV) {v} := Finset.disjoint_singleton_right.mpr hn
  obtain ⟨a,e,he⟩ := transmit_edge hn (by simp : y ∈ ({y} ∪ {x} : Finset TV)) hv
  refine shared_received ht hW hd a ⟨y,by simp⟩ e he hl hk q hw U ?_
  have h' : A \ ({v} ∪ C) = {y} ∪ {x} := by
    have hs : A \ ({v} ∪ C) = (A \ C) \ {v} := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hs, hW, Finset.union_sdiff_cancel_right hd]
  exact active_pair_two h' ha hi hj (history H q) (by simp [history, hw])

end PEPSProofs.ReadoutBorn.SevenBoundary
