import PEPSProofs.ReadoutReplica

/-! A marked component reaching past graph radius `R` contains at least
`R + 2` vertices. -/

open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [LinearOrder V]

theorem rootComponent_card_ge_of_outside (G : SimpleGraph V) (T : Finset V) (v w : V)
    (R : ℕ) (hw : w ∈ replicaRootComponent G T v) (hout : ¬G.edist v w ≤ R) :
    R + 2 ≤ (replicaRootComponent G T v).card := by
  classical
  obtain ⟨hwT, ⟨walk⟩⟩ := (mem_replicaRootComponent G T v w).mp hw
  let H := (↑(insert v T) : Set V)
  let u : H := ⟨v, Finset.mem_insert_self _ _⟩
  let x : H := ⟨w, hwT⟩
  let p : (G.induce H).Path u x := walk.toPath
  let path := (p : (G.induce H).Walk u x)
  let J := path.support.toFinset.image Subtype.val
  have hJ : J ⊆ replicaRootComponent G T v := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz' := List.mem_toFinset.mp hz
    exact (mem_replicaRootComponent G T v z.val).mpr ⟨z.property, ⟨path.takeUntil z hz'⟩⟩
  have hCard : J.card = path.length + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup p.nodup_support, SimpleGraph.Walk.length_support]
  let pathG : G.Walk v w := path.map (SimpleGraph.Embedding.induce (G := G) H).toHom
  have h_length : pathG.length = path.length := path.length_map (SimpleGraph.Embedding.induce (G := G) H).toHom
  have hDist : G.edist v w ≤ path.length := h_length ▸ pathG.edist_le
  have hR : R < path.length := by
    have h_lt := (not_le.mp hout).trans_le hDist
    exact_mod_cast h_lt
  have h_le := Finset.card_le_card hJ
  omega

theorem torus_rootComponent_card_ge {L : ℕ} [NeZero L] [Fact (1 < L)]
    (T : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ)
    (h : ¬replicaRootComponent (torusGraph L L) T v ⊆ torusPrefixBall v R) :
    R + 2 ≤ (replicaRootComponent (torusGraph L L) T v).card := by
  classical
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp h
  exact rootComponent_card_ge_of_outside (torusGraph L L) T v w R hw (by simpa [torusPrefixBall] using hw')

end PEPSProofs.ReadoutBorn
