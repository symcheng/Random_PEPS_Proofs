import PEPSProofs.BiasConstantMarked
import PEPSProofs.ReadoutContourCountTorusSum
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Regrouping the marked supports by size for `bias:eq:contourcriterion`
and the subsequent use of `fd:eq:supporttail`. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

namespace PEPSProofs.BiasConstant

/-- Extending an ordinary support by the two holes determines a rooted
support. Its size is at least the distance between the holes. -/
theorem connected_sum_le_rooted {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (U : Finset (TorusVertex L L)) (v w : TorusVertex L L) (hv : v ∉ U) (hw : w ∉ U)
    (f : Finset (TorusVertex L L) → ℝ) (hf : ∀ K, 0 ≤ f K) :
    (∑ B ∈ connectedSupports (torusGraph L L) U v w, f (insert v (insert w B))) ≤
      ∑ n ∈ Finset.Icc ((torusGraph L L).dist v w) (L * L),
        ∑ S : RootedTorusSupport v n, f S.val := by
  classical
  let A := connectedSupports (torusGraph L L) U v w
  let K (B : Finset (TorusVertex L L)) := insert v (insert w B)
  let sizes := Finset.Icc ((torusGraph L L).dist v w) (L * L)
  have hsize (B) (hB : B ∈ A) : (K B).card ∈ sizes := by
    refine Finset.mem_Icc.mpr ⟨?_, (Finset.card_le_univ _).trans_eq ?_⟩
    · have hc := (mem_connectedSupports.mp hB).2
      have hvK : v ∈ K B := Finset.mem_insert_self _ _
      have hwK : w ∈ K B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨p, hp, _⟩ := (hc.preconnected ⟨v, hvK⟩ ⟨w, hwK⟩).exists_path_of_dist
      have hd := (torusGraph L L).dist_le (p.map
        (SimpleGraph.Embedding.induce (G := torusGraph L L) (K B : Set (TorusVertex L L))).toHom)
      rw [SimpleGraph.Walk.length_map] at hd
      have hlen := hp.length_lt
      change p.length < Fintype.card ↥(K B) at hlen
      rw [Fintype.card_coe] at hlen
      exact hd.trans hlen.le
    · simp [TorusVertex, Fintype.card_prod, ZMod.card]
  have recover (B : A) : K B.val ∩ U = B.val := by
    simp only [K, Finset.insert_inter_of_notMem hv, Finset.insert_inter_of_notMem hw]
    exact Finset.inter_eq_left.mpr (mem_connectedSupports.mp B.property).1
  let e : A ↪ Σ n : ℕ, RootedTorusSupport v n := by
    refine ⟨fun B ↦ ⟨(K B.val).card, ⟨K B.val, Finset.mem_insert_self _ _, rfl,
      (mem_connectedSupports.mp B.property).2⟩⟩, ?_⟩
    intro B C h
    have he : K B.val ∩ U = K C.val ∩ U :=
      congrArg (fun p : Σ n : ℕ, RootedTorusSupport v n ↦ p.2.val ∩ U) h
    exact Subtype.ext ((recover B).symm.trans (he.trans (recover C)))
  let g (p : Σ n : ℕ, RootedTorusSupport v n) := f p.2.val
  have hsub : A.attach.map e ⊆ sizes.sigma (fun n ↦
      (Finset.univ : Finset (RootedTorusSupport v n))) := by
    intro p hp
    obtain ⟨B, -, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_sigma.mpr ⟨hsize B.val B.property, Finset.mem_univ _⟩
  calc
    _ = ∑ B ∈ A.attach, g (e B) := (Finset.sum_attach A fun B ↦ f (K B)).symm
    _ = ∑ p ∈ A.attach.map e, g p := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ p ∈ sizes.sigma (fun n ↦ (Finset.univ : Finset (RootedTorusSupport v n))), g p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hf p.2.val
    _ = _ := Finset.sum_sigma sizes (fun _ ↦ Finset.univ) g

end PEPSProofs.BiasConstant
