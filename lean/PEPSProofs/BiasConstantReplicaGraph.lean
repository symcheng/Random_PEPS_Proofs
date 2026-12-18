import PEPSProofs.BiasConstantPairingBits
import PEPSProofs.BiasConstantPartialReduction

/-! The configurations of the squared two-hole activity in
`bias:prop:partialsix`. Each of the two layers must be connected on the
given support. The union is used only after expanding both layers. -/

noncomputable section

namespace PEPSProofs.BiasConstant

open SimpleGraph PartialSpin

abbrev ReplicaConfig (V : Type*) := (V → FourBits) × (Sym2 V → BondBits)
abbrev ReplicaIndex := Fin 2 × TorusLegs (Fin 2)

variable {V : Type*} [DecidableEq V]

/-- A padded leg that does not meet the support can be sent to a diagonal
pair, since that pair must be unmarked. -/
structure Ports (G : SimpleGraph V) where
  edge : V → Fin 4 → Sym2 V
  covers : ∀ (v w : V), G.Adj v w → ∃ d, edge v d = s(v,w)

variable [Fintype V]

def marks (z : ReplicaConfig V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ z.2 e ≠ 0

def layer (z : ReplicaConfig V) (S : Finset (Fin 4)) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ ∃ i ∈ S, (z.2 e).1 i ≠ 0 ∨ (z.2 e).2 i ≠ 0

theorem marks_eq (z : ReplicaConfig V) : marks z = layer z {0,1} ∪ layer z {2,3} := by
  ext e
  simp only [marks, layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro h
    by_contra! hn
    apply h
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp_all
  · rintro (⟨i, -, hi⟩ | ⟨i, -, hi⟩) he <;> simp [he] at hi

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def replicaConfigs : Finset (ReplicaConfig V) :=
  Finset.univ.filter fun z ↦
    layer z {0,1} ∈ spanningSets G ∧ layer z {2,3} ∈ spanningSets G

variable {G}

theorem marks_spanning {z : ReplicaConfig V} (hz : z ∈ replicaConfigs G) :
    marks z ∈ spanningSets G := by
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨ha', hc⟩ := (mem_spanningSets G).mp ha
  rw [marks_eq, mem_spanningSets]
  refine ⟨Finset.union_subset ha' ((mem_spanningSets G).mp hb).1, ?_⟩
  exact hc.mono (fromEdgeSet_mono (fun _ h ↦ Finset.mem_union_left _ h))

theorem Fits.map {I J : Type*} [Zero I] [Zero J] {p : Pair4} {a b : Fin 4 → I}
    (h : Fits p a b) (f : I → J) (hf : f 0 = 0) :
    Fits p (fun i ↦ f (a i)) (fun i ↦ f (b i)) := by
  exact ⟨fun i hi ↦ (congrArg f (h.1 i hi)).trans hf,
    fun i hi ↦ (congrArg f (h.2.1 i hi)).trans hf,
    fun i ↦ congrArg f (h.2.2 i)⟩

variable (P : Ports G)

def Ports.indices (z : ReplicaConfig V) (v : V) (f : BondBits → FourBits) (j : Fin 4) :
    ReplicaIndex :=
  (z.1 v j, f (z.2 (P.edge v 0)) j, f (z.2 (P.edge v 1)) j,
    f (z.2 (P.edge v 2)) j, f (z.2 (P.edge v 3)) j)

def Ports.Accepts (z : ReplicaConfig V) (v : V) (p : Pair4) : Prop :=
  Fits p (P.indices z v Prod.fst) (P.indices z v Prod.snd)

instance (z : ReplicaConfig V) (v : V) (p : Pair4) : Decidable (P.Accepts z v p) := by
  unfold Ports.Accepts
  infer_instance

variable {P} {z : ReplicaConfig V} {v : V} {p : Pair4}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Ports.Accepts.physical (h : P.Accepts z v p) : Fits p (z.1 v) (z.1 v) := by
  exact Fits.map h Prod.fst rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Ports.Accepts.edge (h : P.Accepts z v p) {w : V} (hv : G.Adj v w) :
    Fits p (z.2 s(v,w)).1 (z.2 s(v,w)).2 := by
  obtain ⟨d, he⟩ := P.covers v w hv
  rw [← he]
  fin_cases d
  · exact Fits.map h (fun x ↦ x.2.1) rfl
  · exact Fits.map h (fun x ↦ x.2.2.1) rfl
  · exact Fits.map h (fun x ↦ x.2.2.2.1) rfl
  · exact Fits.map h (fun x ↦ x.2.2.2.2) rfl

theorem Ports.Accepts.meets_layer [Nontrivial V] (h : P.Accepts z v p)
    {S : Finset (Fin 4)} (hs : layer z S ∈ spanningSets G) :
    ∃ i ∈ S, i ∈ used p := by
  obtain ⟨hsub, hc⟩ := (mem_spanningSets G).mp hs
  obtain ⟨o, ho⟩ := exists_ne v
  obtain ⟨w, hw, -⟩ := PEPSProofs.ReadoutBorn.exists_adjacent_closer hc o v ho.symm
  have he : s(v,w) ∈ layer z S := hw.symm.1
  have hf := h.edge (w := w) (mem_edgeFinset.mp (hsub he))
  obtain ⟨i, hi, hbit⟩ := (Finset.mem_filter.mp he).2
  refine ⟨i, hi, Finset.mem_union.mpr ?_⟩
  rcases hbit with ha | hb
  · left
    exact by_contra fun hn ↦ ha (hf.1 i (Finset.mem_compl.mpr hn))
  · right
    exact by_contra fun hn ↦ hb (hf.2.1 i (Finset.mem_compl.mpr hn))

theorem Ports.Accepts.meets [Nontrivial V] (h : P.Accepts z v p)
    (hz : z ∈ replicaConfigs G) : MeetsBoth p := by
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hz).2
  simpa [MeetsBoth] using And.intro (h.meets_layer h₁) (h.meets_layer h₂)

end PEPSProofs.BiasConstant
