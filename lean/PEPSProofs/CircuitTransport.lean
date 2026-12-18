import PEPSProofs.ArithmeticCircuit
import PEPSProofs.GraphSupport

/-! Reindexing the active rows does not perform scalar arithmetic. -/

namespace PEPSProofs.Circuit

variable {Ω : Type} {Γ : Set (Wire Ω)} {D p : ℕ}

/-- Moving a row to the guarded rectangle only reindexes a wire or pads with zero. -/
theorem transport {V W : Type} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {U : Finset V} {S : Finset W} (iso : SupportIncidenceIso G U H S)
    (A : Ω → SiteRows G D p) (hA : ∀ v s i, Cost Γ 0 (fun x ↦ A x v s i))
    (w : W) (s : Fin p) (i : SiteIndex H D w) :
    Cost Γ 0 (fun x ↦ iso.transportRows (A x) w s i) := by
  by_cases hw : w ∈ S
  · suffices ∀ (u : S) (j : SiteIndex H D u.1),
        Cost Γ 0 (fun x ↦ iso.transportRows (A x) u.1 s j) from this ⟨w, hw⟩ i
    intro u
    obtain ⟨v, rfl⟩ := iso.site.surjective u
    intro j
    have heq (x : Ω) : iso.transportRows (A x) (iso.site v).1 s j =
        A x v.1 s (j ∘ iso.incident v) := by
      simpa [Function.comp_def] using iso.transportRows_apply (A x) v s (j ∘ iso.incident v)
    simp only [heq]
    exact hA _ _ _
  · simp only [SupportIncidenceIso.transportRows, dite_eq_right hw]
    exact Builds.const 0

end PEPSProofs.Circuit
