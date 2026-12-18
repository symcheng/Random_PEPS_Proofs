import PEPSProofs.ReadoutRoot
import PEPSProofs.GraphSupport

/-! The finite two-replica network and the cancellation of a marked component
which lies entirely inside the comparison region. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

abbrev ReplicaLabels (G : SimpleGraph V) (D : ℕ) := Edge G → Fin D × Fin D

abbrev ReplicaIndex (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) :=
  SiteIndex G D v × SiteIndex G D v

abbrev ReplicaOperators (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :=
  (v : V) → Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ

def replicaAtSite (v : V) (x : ReplicaLabels G D) : ReplicaIndex G D v :=
  (atSite v (fun e ↦ (x e).1), atSite v (fun e ↦ (x e).2))

def replicaContraction (M : ReplicaOperators G D) : ℂ :=
  ∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D,
    ∏ v, M v (replicaAtSite v x) (replicaAtSite v y)

def replicaTensor {ι : Type*} (M N : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun i j ↦ M i.1 j.1 * N i.2 j.2

private theorem replicaTensor_swap {ι : Type*} (M N : Matrix ι ι ℂ) (i j : ι × ι) :
    replicaTensor M N i.swap j.swap = replicaTensor N M i j := by
  simp [replicaTensor, mul_comm]

theorem replicaTensor_one {ι : Type*} [DecidableEq ι] :
    replicaTensor (1 : Matrix ι ι ℂ) 1 = 1 := by
  ext i j
  simp only [replicaTensor, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- The support term with the two antisymmetrized insertions at `v`. -/
def replicaActivity (M : SiteOperators G D) (B T : Finset V) (v : V)
    (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) : ReplicaOperators G D :=
  Function.update (fun w ↦ if w ∈ T then
    replicaTensor (M w) (if w ∈ B then M w else 1) - 1 else 1) v
    (replicaTensor K (M v) - replicaTensor (M v) K)

omit [Fintype V] [DecidableRel G.Adj] in
private def swapReplicaEdges (S : Finset V) : ReplicaLabels G D ≃ ReplicaLabels G D :=
  Equiv.piCongrRight fun e ↦
    if edgeTouches S e then Equiv.prodComm (Fin D) (Fin D) else Equiv.refl _

private def swapReplicaSite (S : Finset V) (v : V) : ReplicaIndex G D v → ReplicaIndex G D v :=
  fun i ↦ (fun e ↦ if edgeTouches S e.val then i.2 e else i.1 e,
    fun e ↦ if edgeTouches S e.val then i.1 e else i.2 e)

omit [Fintype V] in
private theorem swapReplicaSite_injective (S : Finset V) (v : V) :
    Function.Injective (swapReplicaSite (G := G) (D := D) S v) := by
  apply Function.Involutive.injective
  intro i
  apply Prod.ext <;> funext e <;> by_cases he : edgeTouches S e.val <;> simp [swapReplicaSite, he]

omit [Fintype V] in
private theorem replicaAtSite_swapReplicaEdges (S : Finset V) (v : V) (x : ReplicaLabels G D) :
    replicaAtSite v (swapReplicaEdges S x) = swapReplicaSite S v (replicaAtSite v x) := by
  apply Prod.ext <;> funext e <;> by_cases he : edgeTouches S e.val <;>
    simp only [replicaAtSite, swapReplicaEdges, swapReplicaSite, atSite, Equiv.piCongrRight_apply,
      Pi.map_apply, he, ite_false, ite_true, Equiv.prodComm_apply, Equiv.refl_apply, Prod.swap]

omit [Fintype V] in
private theorem replicaAtSite_swap_of_mem (S : Finset V) (v : V) (hv : v ∈ S) (x : ReplicaLabels G D) :
    replicaAtSite v (swapReplicaEdges S x) = (replicaAtSite v x).swap := by
  rw [replicaAtSite_swapReplicaEdges]
  apply Prod.ext <;> funext e
  all_goals
    have he : edgeTouches S e.val := (incidentToTouch (G := G) ⟨v, hv⟩ e).property
    simp only [swapReplicaSite, he, ite_true, Prod.swap]

omit [Fintype V] in
private theorem replicaAtSite_swap_of_disjoint (S : Finset V) (v : V)
    (hv : ∀ e : IncidentEdge G v, ¬edgeTouches S e.val) (x : ReplicaLabels G D) :
    replicaAtSite v (swapReplicaEdges S x) = replicaAtSite v x := by
  rw [replicaAtSite_swapReplicaEdges]
  apply Prod.ext <;> funext e <;> simp [swapReplicaSite, hv e]

private theorem replicaIdentity_swap (S : Finset V) (v : V) (x y : ReplicaLabels G D) :
    (1 : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ)
      (replicaAtSite v (swapReplicaEdges S x)) (replicaAtSite v (swapReplicaEdges S y)) =
    (1 : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ) (replicaAtSite v x) (replicaAtSite v y) := by
  rw [replicaAtSite_swapReplicaEdges, replicaAtSite_swapReplicaEdges]
  simp only [Matrix.one_apply, (swapReplicaSite_injective S v).eq_iff]

/-- Swap replicas on all edges incident to a component contained in `B`.
The marked tensor changes sign and every other site gives the same factor. -/
theorem replicaActivity_eq_zero_of_separated (M : SiteOperators G D) (B T S : Finset V)
    (v : V) (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ)
    (hvS : v ∈ S) (hSB : S ⊆ B)
    (hSep : ∀ w ∈ T, w ∉ S → ∀ e : IncidentEdge G w, ¬edgeTouches S e.val) :
    replicaContraction (replicaActivity M B T v K) = 0 := by
  let A := replicaActivity M B T v K
  let f (x y : ReplicaLabels G D) (w : V) := A w (replicaAtSite w x) (replicaAtSite w y)
  let swap : ReplicaLabels G D ≃ ReplicaLabels G D := swapReplicaEdges S
  have hroot (x y : ReplicaLabels G D) : f (swap x) (swap y) v = - f x y v := by
    simp only [f, A, replicaActivity, Function.update_self, swap, replicaAtSite_swap_of_mem S v hvS,
      Matrix.sub_apply, replicaTensor_swap, neg_sub]
  have hrest (x y : ReplicaLabels G D) (w : V) (hwv : w ≠ v) : f (swap x) (swap y) w = f x y w := by
    simp only [f, A, replicaActivity, Function.update_of_ne hwv, swap]
    by_cases hwT : w ∈ T
    · rw [ite_eq_left hwT]
      by_cases hwS : w ∈ S
      · simp only [hSB hwS, ite_true, Matrix.sub_apply]
        rw [replicaIdentity_swap, replicaAtSite_swap_of_mem S w hwS, replicaAtSite_swap_of_mem S w hwS,
          replicaTensor_swap]
      · simp only [replicaAtSite_swap_of_disjoint S w (hSep w hwT hwS)]
    · simp only [hwT, ite_false, replicaIdentity_swap]
  have hsign (x y : ReplicaLabels G D) :
      (∏ w, f (swap x) (swap y) w) = - (∏ w, f x y w) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), ← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
      hroot, mul_neg]
    have h_eq : ∏ w ∈ Finset.univ.erase v, f (swap x) (swap y) w =
        ∏ w ∈ Finset.univ.erase v, f x y w := by
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      exact hrest x y w (Finset.ne_of_mem_erase hw)
    rw [h_eq]
  let C := replicaContraction A
  have hC : C = -C := calc
    C = ∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, ∏ w, f (swap x) (swap y) w := by
      unfold C replicaContraction
      rw [← swap.sum_comp (fun x ↦ ∑ y : ReplicaLabels G D, ∏ w, f x y w)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (swap.sum_comp (fun y ↦ ∏ w, f (swap x) y w)).symm
    _ = -C := by simp_rw [hsign, Finset.sum_neg_distrib]; rfl
  change C = 0
  linear_combination hC / 2

/-- The component of the marked root in the graph induced by the selected
sites together with that root. -/
def replicaRootComponent (G : SimpleGraph V) (T : Finset V) (v : V) : Finset V := by
  classical
  exact ((Finset.univ : Finset {w // w ∈ insert v T}).filter
    ((G.induce (↑(insert v T) : Set V)).Reachable ⟨v, Finset.mem_insert_self _ _⟩)).image Subtype.val

omit [Fintype V] in
theorem mem_replicaRootComponent (G : SimpleGraph V) (T : Finset V) (v w : V) :
    w ∈ replicaRootComponent G T v ↔ ∃ hw : w ∈ insert v T,
      (G.induce (↑(insert v T) : Set V)).Reachable ⟨v, Finset.mem_insert_self _ _⟩ ⟨w, hw⟩ := by
  classical
  unfold replicaRootComponent
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact ⟨u.property, (Finset.mem_filter.mp hu).2⟩
  · rintro ⟨hw, hr⟩
    exact Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩

omit [Fintype V] in
private theorem replicaRootComponent_closed (G : SimpleGraph V) (T : Finset V) (v w y : V)
    (hw : w ∈ insert v T) (hy : y ∈ replicaRootComponent G T v) (hay : G.Adj y w) :
    w ∈ replicaRootComponent G T v := by
  obtain ⟨hy', hr⟩ := (mem_replicaRootComponent G T v y).mp hy
  have ha : (G.induce (↑(insert v T) : Set V)).Adj ⟨y, hy'⟩ ⟨w, hw⟩ := hay
  exact (mem_replicaRootComponent G T v w).mpr ⟨hw, hr.trans ha.reachable⟩

/-- In the determinant expansion, a term supported on a root component
contained in the local ball vanishes exactly. -/
theorem replicaActivity_eq_zero_of_rootComponent_subset (M : SiteOperators G D) (B T : Finset V)
    (v : V) (K : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ)
    (hB : replicaRootComponent G T v ⊆ B) : replicaContraction (replicaActivity M B T v K) = 0 := by
  apply replicaActivity_eq_zero_of_separated M B T (replicaRootComponent G T v) v K
  · exact (mem_replicaRootComponent G T v v).mpr ⟨Finset.mem_insert_self _ _, SimpleGraph.Reachable.rfl⟩
  · exact hB
  · intro w hw hwS e heS
    have hw' : w ∈ insert v T := Finset.mem_insert_of_mem hw
    have hadj := e.val.property.2
    rcases e.property with h | h <;> rcases heS with hs | hs
    · exact hwS (h ▸ hs)
    · exact hwS (replicaRootComponent_closed G T v w _ hw' hs (by simpa only [h] using hadj.symm))
    · exact hwS (replicaRootComponent_closed G T v w _ hw' hs (by simpa only [h] using hadj))
    · exact hwS (h ▸ hs)

end PEPSProofs.ReadoutBorn
