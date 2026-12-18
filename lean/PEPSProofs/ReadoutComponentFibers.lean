import PEPSProofs.ReadoutReplica

/-! A support with prescribed root component is that component together
with an arbitrary subset of the exterior of its closed neighborhood. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The complement of the closed graph neighborhood of `S`. -/
def componentExterior (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w ↦ w ∉ S ∧ ∀ y ∈ S, ¬G.Adj y w)

theorem mem_componentExterior (G : SimpleGraph V) (S : Finset V) (w : V) :
    w ∈ componentExterior G S ↔ w ∉ S ∧ ∀ y ∈ S, ¬G.Adj y w := by
  classical
  simp [componentExterior]

omit [Fintype V] in
theorem root_mem_replicaRootComponent (G : SimpleGraph V) (T : Finset V) (v : V) :
    v ∈ replicaRootComponent G T v :=
  (mem_replicaRootComponent G T v v).mpr ⟨Finset.mem_insert_self _ _, SimpleGraph.Reachable.rfl⟩

omit [Fintype V] in
private theorem replicaRootComponent_subset_insert (G : SimpleGraph V) (T : Finset V) (v : V) :
    replicaRootComponent G T v ⊆ insert v T := fun w hw ↦ ((mem_replicaRootComponent G T v w).mp hw).choose

omit [Fintype V] in
private theorem replicaRootComponent_neighbor_mem (G : SimpleGraph V) (T : Finset V) (v w y : V)
    (hw : w ∈ insert v T) (hy : y ∈ replicaRootComponent G T v) (hay : G.Adj y w) :
    w ∈ replicaRootComponent G T v := by
  obtain ⟨hy', hr⟩ := (mem_replicaRootComponent G T v y).mp hy
  have ha : (G.induce (↑(insert v T) : Set V)).Adj ⟨y, hy'⟩ ⟨w, hw⟩ := hay
  exact (mem_replicaRootComponent G T v w).mpr ⟨hw, hr.trans ha.reachable⟩

omit [Fintype V] in
private theorem replicaRootComponent_mono (G : SimpleGraph V) (v : V) {S T : Finset V} (h : S ⊆ T) :
    replicaRootComponent G S v ⊆ replicaRootComponent G T v := by
  intro w hw
  obtain ⟨hwS, ⟨p⟩⟩ := (mem_replicaRootComponent G S v w).mp hw
  have h_inc : (↑(insert v S) : Set V) ⊆ ↑(insert v T) := Finset.insert_subset_insert _ h
  exact (mem_replicaRootComponent G T v w).mpr ⟨h_inc hwS,
    ⟨p.map (SimpleGraph.induceHomOfLE (G := G) h_inc).toHom⟩⟩

omit [Fintype V] in
theorem replicaRootComponent_erase_idem (G : SimpleGraph V) (T : Finset V) (v : V) :
    replicaRootComponent G ((replicaRootComponent G T v).erase v) v = replicaRootComponent G T v := by
  classical
  let R := replicaRootComponent G T v
  have hvR : v ∈ R := root_mem_replicaRootComponent G T v
  refine le_antisymm (replicaRootComponent_mono G v ?_) ?_
  · intro w hw
    exact (Finset.mem_insert.mp (replicaRootComponent_subset_insert G T v (Finset.mem_of_mem_erase hw))).resolve_left
      (Finset.ne_of_mem_erase hw)
  · intro w hw
    obtain ⟨hwT, ⟨p⟩⟩ := (mem_replicaRootComponent G T v w).mp hw
    let q : G.Walk v w := p.map (SimpleGraph.Embedding.induce (G := G) (↑(insert v T) : Set V)).toHom
    have h_support (y : V) (hy : y ∈ q.support) : y ∈ insert v (R.erase v) := by
      have h_list : q.support = p.support.map Subtype.val :=
        p.support_map (SimpleGraph.Embedding.induce (G := G) (↑(insert v T) : Set V)).toHom
      rw [h_list] at hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [Finset.insert_erase hvR]
      exact (mem_replicaRootComponent G T v u.val).mpr ⟨u.property, ⟨p.takeUntil u hu⟩⟩
    exact (mem_replicaRootComponent G (R.erase v) v w).mpr
      ⟨h_support w q.end_mem_support, ⟨q.induce (↑(insert v (R.erase v)) : Set V) h_support⟩⟩

theorem replicaRootComponent_sdiff_subset_exterior (G : SimpleGraph V) (T : Finset V) (v : V) :
    T \ replicaRootComponent G T v ⊆ componentExterior G (replicaRootComponent G T v) := by
  intro w hw
  obtain ⟨hwT, hwC⟩ := Finset.mem_sdiff.mp hw
  exact (mem_componentExterior G _ w).mpr
    ⟨hwC, fun y hy hadj ↦ hwC (replicaRootComponent_neighbor_mem G T v w y (Finset.mem_insert_of_mem hwT) hy hadj)⟩

private theorem walk_stays_in_component {G : SimpleGraph V} (S E : Finset V)
    (hE : E ⊆ componentExterior G S) {v w : V} (q : G.Walk v w)
    (hvS : v ∈ S) (h_support : ∀ u ∈ q.support, u ∈ S ∪ E) : w ∈ S := by
  induction q with
  | nil => exact hvS
  | @cons u y w h p ih =>
    have hy : y ∈ S := by
      have hym := h_support y (by simp only [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
      rcases Finset.mem_union.mp hym with hyS | hyE
      · exact hyS
      · exact (((mem_componentExterior G S y).mp (hE hyE)).2 u hvS h).elim
    exact ih hy (fun z hz ↦ h_support z (by simp only [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz))

/-- Adding any set of exterior sites leaves the root component unchanged. -/
theorem replicaRootComponent_union_exterior (G : SimpleGraph V) (S E : Finset V) (v : V)
    (hv : v ∈ S) (hS : replicaRootComponent G (S.erase v) v = S) (hE : E ⊆ componentExterior G S) :
    replicaRootComponent G (S.erase v ∪ E) v = S := by
  refine le_antisymm ?_ ?_
  · intro w hw
    obtain ⟨hwU, ⟨p⟩⟩ := (mem_replicaRootComponent G _ v w).mp hw
    let q : G.Walk v w := p.map (SimpleGraph.Embedding.induce (G := G) (↑(insert v (S.erase v ∪ E)) : Set V)).toHom
    refine walk_stays_in_component S E hE q hv fun u hu ↦ ?_
    have h_list : q.support = p.support.map Subtype.val :=
      p.support_map (SimpleGraph.Embedding.induce (G := G) (↑(insert v (S.erase v ∪ E)) : Set V)).toHom
    rw [h_list] at hu
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    rcases Finset.mem_insert.mp z.property with hz | hz
    · exact Finset.mem_union_left _ (hz.symm ▸ hv)
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp hz).imp Finset.mem_of_mem_erase id)
  · calc
      S = replicaRootComponent G (S.erase v) v := hS.symm
      _ ⊆ replicaRootComponent G (S.erase v ∪ E) v := replicaRootComponent_mono G v Finset.subset_union_left

/-- The connected root supports that survive the interior cancellation. -/
def exteriorRootComponents (G : SimpleGraph V) (B : Finset V) (v : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun S ↦ v ∈ S ∧ replicaRootComponent G (S.erase v) v = S ∧ ¬S ⊆ B)

theorem mem_exteriorRootComponents (G : SimpleGraph V) (B : Finset V) (v : V) (S : Finset V) :
    S ∈ exteriorRootComponents G B v ↔ v ∈ S ∧ replicaRootComponent G (S.erase v) v = S ∧ ¬S ⊆ B := by
  classical
  simp [exteriorRootComponents]

/-- A support surviving cancellation is indexed uniquely by its root
component and a subset of the exterior. -/
theorem sum_by_exteriorRootComponent (G : SimpleGraph V) (B : Finset V) (v : V) (f : Finset V → ℂ) :
    ∑ T ∈ ((Finset.univ.erase v).powerset.filter (fun T ↦ ¬replicaRootComponent G T v ⊆ B)), f T =
      ∑ S ∈ exteriorRootComponents G B v, ∑ E ∈ (componentExterior G S).powerset, f (S.erase v ∪ E) := by
  classical
  let c (T : Finset V) := replicaRootComponent G T v
  let index (T : Finset V) : Σ _ : Finset V, Finset V := ⟨c T, T \ c T⟩
  let restore (z : Σ _ : Finset V, Finset V) := z.1.erase v ∪ z.2
  refine Eq.trans ?_ (Finset.sum_sigma (exteriorRootComponents G B v)
    (fun S ↦ (componentExterior G S).powerset) (fun z ↦ f (restore z)))
  have hc_subset (T : Finset V) : (c T).erase v ⊆ T := by
    intro y hy
    exact (Finset.mem_insert.mp (replicaRootComponent_subset_insert G T v (Finset.mem_of_mem_erase hy))).resolve_left
      (Finset.ne_of_mem_erase hy)
  have hback (T : Finset V) (h : v ∉ T) : restore (index T) = T := by
    change (c T).erase v ∪ (T \ c T) = T
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro (⟨hx, hxC⟩ | ⟨hx, _⟩)
      · exact hc_subset T (Finset.mem_erase.mpr ⟨hx, hxC⟩)
      · exact hx
    · intro hx
      by_cases hC : x ∈ c T
      · exact Or.inl ⟨fun h_eq ↦ h (h_eq ▸ hx), hC⟩
      · exact Or.inr ⟨hx, hC⟩
  have hforward (z : Σ _ : Finset V, Finset V)
      (hS : z.1 ∈ exteriorRootComponents G B v) (hE : z.2 ⊆ componentExterior G z.1) :
      index (restore z) = z := by
    obtain ⟨hv, h_conn, _⟩ := (mem_exteriorRootComponents G B v z.1).mp hS
    have hcomp : c (restore z) = z.1 := replicaRootComponent_union_exterior G z.1 z.2 v hv h_conn hE
    have hsdiff : restore z \ z.1 = z.2 := by
      ext x
      change x ∈ (z.1.erase v ∪ z.2) \ z.1 ↔ x ∈ z.2
      constructor
      · intro hx
        obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp hx).resolve_left (fun h ↦ hn (Finset.mem_of_mem_erase h))
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, ((mem_componentExterior G z.1 x).mp (hE hx)).1⟩
    change (⟨c (restore z), restore z \ c (restore z)⟩ : Σ _ : Finset V, Finset V) = z
    rw [hcomp, hsdiff]
  refine Finset.sum_bij' (fun T _ ↦ index T) (fun z _ ↦ restore z) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have h_ext := (Finset.mem_filter.mp hT).2
    exact Finset.mem_sigma.mpr ⟨(mem_exteriorRootComponents G B v (c T)).mpr
      ⟨root_mem_replicaRootComponent G T v, replicaRootComponent_erase_idem G T v, h_ext⟩,
      Finset.mem_powerset.mpr (replicaRootComponent_sdiff_subset_exterior G T v)⟩
  · intro z hz
    obtain ⟨hS, hE⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hv, h_conn, h_ext⟩ := (mem_exteriorRootComponents G B v z.1).mp hS
    have hE' := Finset.mem_powerset.mp hE
    have hcomp := replicaRootComponent_union_exterior G z.1 z.2 v hv h_conn hE'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.ne_of_mem_erase hx
      · exact fun h ↦ ((mem_componentExterior G z.1 x).mp (hE' hx)).1 (h.symm ▸ hv)
    · simpa only [restore, hcomp] using h_ext
  · intro T hT
    exact hback T fun hv ↦ (Finset.ne_of_mem_erase ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hv)) rfl
  · intro z hz
    exact hforward z (Finset.mem_sigma.mp hz).1 (Finset.mem_powerset.mp (Finset.mem_sigma.mp hz).2)
  · intro T hT
    exact congrArg f (hback T (fun hv ↦ (Finset.ne_of_mem_erase
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hv)) rfl)).symm

end PEPSProofs.ReadoutBorn
