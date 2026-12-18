import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Filling all holes except a chosen exterior component and taking
an individual hole both preserve the connected-phase hypotheses. -/

open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- A complementary component as a set of vertices of the original graph. -/
def complementaryRegion (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

private theorem not_mem_complementaryRegion (C : (G.induce Sᶜ).ConnectedComponent)
    {v : V} (hv : v ∈ S) : v ∉ complementaryRegion C := by
  rintro ⟨u, _, rfl⟩
  exact u.property hv

theorem complementaryRegion_connected (C : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce (complementaryRegion C)).Connected := by
  let f : C.toSimpleGraph →g G.induce (complementaryRegion C) :=
    ⟨fun v ↦ ⟨v.val.val, ⟨v.val, v.property, rfl⟩⟩, fun {_ _} e ↦ e⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, ⟨v, hv, rfl⟩⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  exact C.connected_toSimpleGraph.map f hf

/-- If the occupied set is connected, removing one component of its
complement leaves a connected set. This supplies the second phase for
a hole contour and, choosing the exterior component, for the filled shape. -/
theorem complementaryRegion_compl_connected (hG : G.Connected) (hS : (G.induce S).Connected)
    (C : (G.induce Sᶜ).ConnectedComponent) : (G.induce (complementaryRegion C)ᶜ).Connected := by
  classical
  let D := complementaryRegion C
  let includeS : G.induce S →g G.induce Dᶜ :=
    ⟨fun v ↦ ⟨v.val, not_mem_complementaryRegion C v.property⟩, fun {_ _} e ↦ e⟩
  have hInside {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
      (G.induce Dᶜ).Reachable ⟨a, not_mem_complementaryRegion C ha⟩ ⟨b, not_mem_complementaryRegion C hb⟩ :=
    (hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map includeS
  have hWalk {a b : V} (p : G.Walk a b) (ha : a ∉ D) (hb : b ∈ S) :
      (G.induce Dᶜ).Reachable ⟨a, ha⟩ ⟨b, not_mem_complementaryRegion C hb⟩ := by
    induction p with
    | nil => exact Reachable.rfl
    | @cons a c b e p ih =>
      by_cases haS : a ∈ S
      · exact hInside haS hb
      · have hc : c ∉ D := by
          rintro ⟨u, hu, huc⟩
          have hAdj : (G.induce Sᶜ).Adj u ⟨a, haS⟩ := by
            change G.Adj u.val a
            rw [huc]
            exact e.symm
          exact ha ⟨⟨a, haS⟩, C.mem_supp_of_adj_mem_supp hu hAdj, rfl⟩
        have e' : (G.induce Dᶜ).Adj ⟨a, ha⟩ ⟨c, hc⟩ := e
        exact e'.reachable.trans (ih hc hb)
  obtain ⟨r, hr⟩ := hS.nonempty
  let r' : ↥(Dᶜ) := ⟨r, not_mem_complementaryRegion C hr⟩
  have hReach (x : ↥(Dᶜ)) : (G.induce Dᶜ).Reachable x r' := by
    obtain ⟨p⟩ := hG.preconnected x.val r
    exact hWalk p x.property hr
  exact (SimpleGraph.connected_iff_exists_forall_reachable (G := G.induce Dᶜ)).mpr ⟨r', fun x ↦ (hReach x).symm⟩

end PEPSProofs.ReadoutBorn
