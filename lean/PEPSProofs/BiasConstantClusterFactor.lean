import PEPSProofs.BiasConstantPaste
import PEPSProofs.BiasConstantClusterSum

/-! Factorization across the marked component in `bias:eq:markedidentity`. -/

open SimpleGraph QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {K : Finset V}

theorem copyGram_exterior (P : Ports G) (hi : P.Incident) (a : SingleConfig V)
    (hcut : ∀ u ∈ K, ∀ w ∉ K, a.2 s(u,w) = 0)
    (r : ℂ) (u : V) (hu : u ∉ K) (x : Sample ReplicaIndex) :
    copyGram P r (pasteCopy K 0 a) u x = copyGram P r a u x := by
  have hleg (d : Fin 4) : (pasteCopy K 0 a).2 (P.edge u d) = a.2 (P.edge u d) := by
    obtain ⟨w,hw⟩ := hi u d
    rw [hw]
    by_cases h : w ∈ K
    · rw [Sym2.eq_swap, paste_cross _ _ h hu, hcut _ h _ hu]
    · rw [paste_out _ _ hu h]
  have hp : (pasteCopy K 0 a).1 u = a.1 u := by simp [pasteCopy, hu]
  simp only [copyGram, copyIndex, hleg, hp]

theorem doubleGram_exterior [Fintype V] (P : Ports G) (hi : P.Incident)
    {a : DoubleConfig V} {v w : V} (hv : v ∈ K) (hw : w ∈ K) (hk : cluster v a = K)
    (r : ℂ) (u : V) (hu : u ∉ K) (x : Sample ReplicaIndex) :
    doubleGram P ∅ r (outside K a) u x = doubleGram P {v,w} r a u x := by
  have hc i hi j hj := unmarked_iff.mp (cluster_cut hk i hi j hj)
  have hn : u ∉ ({v,w} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> contradiction
  simp only [doubleGram, Finset.notMem_empty, hn, ↓reduceIte]
  exact congrArg₂ (· * ·)
    (copyGram_exterior P hi a.1 (fun i hi j hj ↦ (hc i hi j hj).1) r u hu x)
    (copyGram_exterior P hi a.2 (fun i hi j hj ↦ (hc i hi j hj).2) r u hu x)

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {A S : Finset (TorusVertex L L)} {v w : TorusVertex L L}
  {a : DoubleConfig (TorusVertex L L)}

def holeSet (S : Finset TV) {v w : TV} (hv : v ∈ S) (hw : w ∈ S) : Finset ↥(S : Set TV) :=
  {⟨v,hv⟩,⟨w,hw⟩}

theorem doubleGram_interior (hv : v ∈ S) (hw : w ∈ S) (ha : Valid TG A a)
    (hk : cluster v a = S) (r : ℂ) (u : (S : Set TV)) (x : Sample ReplicaIndex) :
    doubleGram (supportPorts S) (holeSet S hv hw) r (restrictPair S a) u x =
      doubleGram (fullPorts L) {v,w} r a u.val x := by
  have hd (i : TV) := unmarked_iff.mp (show s(i,i) ∉ doubleMarks a from
    fun h ↦ (ha.edge i i h).1.ne rfl)
  have hc i hi j hj := unmarked_iff.mp (cluster_cut hk i hi j hj)
  have hm : u ∈ holeSet S hv hw ↔ u.val ∈ ({v,w} : Finset TV) := by
    simp only [holeSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  have h₁ := copyGram_restrict S a.1 (fun i ↦ (hd i).1) (fun i hi j hj ↦ (hc i hi j hj).1)
  have h₂ := copyGram_restrict S a.2 (fun i ↦ (hd i).2) (fun i hi j hj ↦ (hc i hi j hj).2)
  simp only [doubleGram, hm, restrictPair, h₁, h₂]

theorem split_product (hv : v ∈ S) (hw : w ∈ S) (hS : S ⊆ A) (ha : Valid TG A a)
    (hk : cluster v a = S) (r : ℂ) (x : nativeTorusSamples L 2 2) :
    (∏ u ∈ A, doubleGram (fullPorts L) {v,w} r a u (x u)) =
      (∏ u : (S : Set TV),
        doubleGram (supportPorts S) (holeSet S hv hw) r (restrictPair S a) u (x u.val)) *
      ∏ u ∈ A \ S, doubleGram (fullPorts L) ∅ r (outside S a) u (x u) := by
  rw [← Finset.prod_sdiff hS, mul_comm]
  congr 1
  · simp_rw [doubleGram_interior hv hw ha hk]
    exact (Finset.prod_subtype S (fun _ ↦ Iff.rfl)
      (fun u ↦ doubleGram (fullPorts L) {v,w} r a u (x u)))
  · refine Finset.prod_congr rfl fun u hu ↦ ?_
    exact (doubleGram_exterior (fullPorts L) (fullPorts_incident L) hv hw hk
      r u (Finset.mem_sdiff.mp hu).2 (x u)).symm

theorem clusterWeight_factor (hv : v ∈ S) (hw : w ∈ S) (hS : S ⊆ A)
    (r : ℂ) (x : nativeTorusSamples L 2 2) :
    clusterWeight (fullPorts L) r x A v w S =
      doubleNetwork (supportPorts S) (holeSet S hv hw) r (fun u ↦ x u.val) *
      ∑ c ∈ labels TG (A \ S), ∏ u ∈ A \ S, doubleGram (fullPorts L) ∅ r c u (x u) := by
  unfold clusterWeight doubleNetwork
  exact sum_cluster_factor hv hS _ _ _ (fun _ ha hk ↦ split_product hv hw hS ha hk r x)

end PEPSProofs.BiasConstant
