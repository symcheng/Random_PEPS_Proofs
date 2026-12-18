import PEPSProofs.BiasConstantDoubleReduction

/-! Configurations on the full torus in `bias:eq:markedidentity`.
All nonedges have the unique zero label. -/

open SimpleGraph TNLean.PEPS QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def singleConfigs : Finset (SingleConfig V) :=
  Finset.univ.filter fun a ↦ ∀ e, e ∉ G.edgeFinset → a.2 e = 0

theorem mem_singleConfigs (a : SingleConfig V) :
    a ∈ singleConfigs G ↔ ∀ e, e ∉ G.edgeFinset → a.2 e = 0 := by
  simp [singleConfigs]

variable (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

def fullEdge (v : TorusVertex L L) (d : Fin 4) : Sym2 (TorusVertex L L) :=
  let e := (torusIncidentLeg v d).val.val
  s(e.1, e.2)

theorem fullEdge_covers (v w : TorusVertex L L) (h : (torusGraph L L).Adj v w) :
    ∃ d, fullEdge L v d = s(v,w) := by
  have hep := ManyBody.Edge.ofAdj_endpoints h
  have hi : (ManyBody.Edge.ofAdj h).val.1 = v ∨ (ManyBody.Edge.ofAdj h).val.2 = v :=
    hep.imp And.left And.right
  obtain ⟨d, hd⟩ := torusIncidentLeg_surjective v ⟨ManyBody.Edge.ofAdj h, hi⟩
  refine ⟨d, ?_⟩
  unfold fullEdge
  rw [hd]
  rcases hep with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [hl, hr, Sym2.eq_swap]

def fullPorts : Ports (torusGraph L L) :=
  ⟨fullEdge L, fullEdge_covers L⟩

/-- All four outgoing labels really meet the site. -/
def Ports.Incident {W : Type*} {Γ : SimpleGraph W} (P : Ports Γ) : Prop :=
  ∀ v d, ∃ u, P.edge v d = s(v,u)

theorem fullPorts_incident : (fullPorts L).Incident := by
  intro v d
  let e := (torusIncidentLeg v d).val.val
  change ∃ u, s(e.1, e.2) = s(v,u)
  have he : e.1 = v ∨ e.2 = v := (torusIncidentLeg v d).property
  rcases he with h | h
  · exact ⟨e.2, by rw [h]⟩
  · exact ⟨e.1, by rw [h, Sym2.eq_swap]⟩

end PEPSProofs.BiasConstant
