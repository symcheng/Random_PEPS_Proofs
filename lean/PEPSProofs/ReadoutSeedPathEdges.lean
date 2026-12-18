import PEPSProofs.ReadoutSeedGraphSplit
import PEPSProofs.ReadoutSeedTorusPath

/-! The induced three-vertex path has the two incident bonds used by the
pure Gaussian path. -/

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def seedPath_internalEdgeEquiv (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) (hca : ¬G.Adj c a) :
    Fin 2 ≃ (seedCut (G := G) ({a, b, c}ᶜ : Finset V)).InternalEdge := by
  classical
  let S : Finset V := {a, b, c}
  let d := seedCut (G := G) Sᶜ
  let e₁ : d.InternalEdge := ⟨Edge.ofAdj hab, by
    rcases Edge.ofAdj_endpoints hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [IsInternal, d, seedCut, S, h₁, h₂]⟩
  let e₂ : d.InternalEdge := ⟨Edge.ofAdj hbc, by
    rcases Edge.ofAdj_endpoints hbc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [IsInternal, d, seedCut, S, h₁, h₂]⟩
  have hne : e₁ ≠ e₂ := by
    intro h
    have he : Edge.ofAdj hab = Edge.ofAdj hbc := congrArg Subtype.val h
    rcases Edge.ofAdj_endpoints hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [he] at h₁ h₂ <;>
      rcases Edge.ofAdj_endpoints hbc with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact (G.ne_of_adj hab) (h₁.symm.trans h₃)
    · exact hac (h₁.symm.trans h₃)
    · exact hac (h₂.symm.trans h₄)
    · exact (G.ne_of_adj hab) (h₂.symm.trans h₄)
  let f (i : Fin 2) := if i = 0 then e₁ else e₂
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hs : Function.Surjective f := by
    intro e
    have hV : e.val.val.1 ∈ S ∧ e.val.val.2 ∈ S := by
      simpa only [IsInternal, d, seedCut, Finset.mem_compl, not_not] using e.property
    have hl : e.val.val.1 = a ∨ e.val.val.1 = b ∨ e.val.val.1 = c := by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hV.1
    have hr : e.val.val.2 = a ∨ e.val.val.2 = b ∨ e.val.val.2 = c := by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hV.2
    have hAdj := e.val.property.2
    have he₁ (h : (a = e.val.val.1 ∧ b = e.val.val.2) ∨ (a = e.val.val.2 ∧ b = e.val.val.1)) :
        ∃ i, f i = e :=
      ⟨0, by simpa only [f, ite_true] using Subtype.ext (Edge.ofAdj_eq_of_endpoints hab e.val h)⟩
    have he₂ (h : (b = e.val.val.1 ∧ c = e.val.val.2) ∨ (b = e.val.val.2 ∧ c = e.val.val.1)) :
        ∃ i, f i = e :=
      ⟨1, by simpa [f] using Subtype.ext (Edge.ofAdj_eq_of_endpoints hbc e.val h)⟩
    rcases hl with hl | hl | hl <;> rcases hr with hr | hr | hr
    all_goals first
      | exact he₁ (Or.inl ⟨hl.symm, hr.symm⟩)
      | exact he₁ (Or.inr ⟨hr.symm, hl.symm⟩)
      | exact he₂ (Or.inl ⟨hl.symm, hr.symm⟩)
      | exact he₂ (Or.inr ⟨hr.symm, hl.symm⟩)
      | rw [hl, hr] at hAdj
        exact ((G.ne_of_adj hAdj) rfl).elim
      | rw [hl, hr] at hAdj
        exact (hca hAdj).elim
      | rw [hl, hr] at hAdj
        exact (hca hAdj.symm).elim
  exact Equiv.ofBijective f ⟨hf, hs⟩

theorem seedPath_internalEdge_card (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) (hca : ¬G.Adj c a) :
    Fintype.card (seedCut (G := G) ({a, b, c}ᶜ : Finset V)).InternalEdge = 2 :=
  (Fintype.card_congr (seedPath_internalEdgeEquiv a b c hab hbc hac hca).symm).trans (Fintype.card_fin 2)

theorem seedTorusPath_internalEdge_card {L : ℕ} [NeZero L] [Fact (1 < L)]
    [LinearOrder (TorusVertex L L)] (hL : 4 ≤ L) (a b c : TorusVertex L L)
    (hab : (torusGraph L L).Adj a b) (hbc : (torusGraph L L).Adj b c)
    (hac : a ≠ c) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    Fintype.card (seedCut (G := torusGraph L L) ({a, b, c}ᶜ : Finset (TorusVertex L L))).InternalEdge = 2 :=
  seedPath_internalEdge_card a b c hab hbc hac (seedTorus_third_endpoint_not_adj hL hab hbc)

end PEPSProofs.ReadoutBorn
