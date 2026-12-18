import PEPSProofs.BiasConstantFullPorts

/-! Restriction to a marked component in `bias:eq:markedidentity`.
Each leg crossing the cut has the same zero label as its projected diagonal. -/

open TNLean.PEPS QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

def restrictCopy {V : Type*} (K : Finset V) (a : SingleConfig V) : SingleConfig ↥K :=
  (fun v ↦ a.1 v.val, fun e ↦ a.2 (Sym2.map Subtype.val e))

theorem copyGram_restrict {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (K : Finset (TorusVertex L L)) (a : SingleConfig (TorusVertex L L))
    (hdiag : ∀ u, a.2 s(u,u) = 0)
    (hcut : ∀ u ∈ K, ∀ w ∉ K, a.2 s(u,w) = 0)
    (r : ℂ) (v : K) (x : Sample ReplicaIndex) :
    copyGram (supportPorts K) r (restrictCopy K a) v x = copyGram (fullPorts L) r a v.val x := by
  have hleg (d : Fin 4) :
      (restrictCopy K a).2 ((supportPorts K).edge v d) = a.2 ((fullPorts L).edge v.val d) := by
    let f := fun u ↦ (if h : u ∈ K then (⟨u, h⟩ : K) else v).val
    change a.2 (Sym2.map f ((fullPorts L).edge v.val d)) = _
    obtain ⟨w, hw⟩ := fullPorts_incident L v.val d
    rw [hw, Sym2.map_mk]
    by_cases h : w ∈ K
    · simp [f, h]
    · simp [f, h, hdiag, hcut v.val v.property w h]
  simp only [copyGram, copyIndex, hleg]
  rfl

end PEPSProofs.BiasConstant
