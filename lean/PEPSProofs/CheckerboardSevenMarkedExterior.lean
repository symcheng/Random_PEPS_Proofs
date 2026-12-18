import PEPSProofs.CheckerboardSevenMarkedExpansion

/-! Sum over the free exterior mask for each fixed pair of bond labels.
Here X = V ∖ H(S) retains neighbors of S outside all selected faces. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph)
open ManyBody (Edge)
open scoped Classical

variable {L K : ℕ} [NeZero L] [Fact (1 < L)] [NeZero K]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "halo" => checkerboardSevenFaceHalo (L := L)
variable {S A B : Finset (TorusVertex L L)} {r : TorusVertex L L} {l : ReplicaLabels (torusGraph L L) K}

/-- The support grows internally, and both labels vanish on each cut edge. -/
def Isolated (S : Finset TV) (r : TV) (l : ReplicaLabels Γ K) : Prop :=
  support S r l = S ∧ ∀ e, edgeTouches S e → l e ≠ (0, 0) → edgeInside S e

theorem isolated_of_selected (hs : support A r l = S) (hl : Compatible A l) :
    Isolated S r l := by
  have ht : Stable halo (marked l) r A S := hs ▸ support_stable A r l
  exact ⟨cluster_internal (H := halo) (fun _ _ h ↦ checkerboardSevenFaceHalo_mono h) hs,
    marked_inside ht hl⟩

theorem isolated_support (hi : Isolated S r l) (E : Finset TV) (he : E ⊆ Finset.univ \ halo S) :
    r ∈ S ∪ E ∧ support (S ∪ E) r l = S := by
  have hr := (support_stable S r l).1
  rw [hi.1] at hr
  have hsub : S ⊆ S ∪ E := Finset.subset_union_left
  refine ⟨hsub hr, Finset.Subset.antisymm (cluster_le ⟨hr, ?_⟩)
    ((le_of_eq hi.1.symm).trans
      (cluster_mono (H := halo) (fun _ _ h ↦ checkerboardSevenFaceHalo_mono h) hsub))⟩
  intro y hy hit
  rcases hit with hh | ⟨x, hx, hxy, hn⟩
  · exact (Finset.mem_union.mp hy).resolve_right fun h ↦ (Finset.mem_sdiff.mp (he h)).2 hh
  · rcases Edge.ofAdj_endpoints hxy with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv ▸ (hi.2 _ (Or.inl (hu.symm ▸ hx)) hn).2
    · exact hu ▸ (hi.2 _ (Or.inr (hv.symm ▸ hx)) hn).1

variable (f k : Coefficients (torusGraph L L) K)

/-- Remove the test for a nonzero representative of the fiber. -/
theorem mask_total (B S : Finset TV) (r : TV) (l : ReplicaLabels Γ K) :
    ∑ T ∈ Finset.univ.filter (fun T ↦ r ∈ T ∧ support T r l = S), weight f k B T r l =
      if Isolated S r l then
        ∑ E ∈ (Finset.univ \ halo S).powerset, weight f k B (S ∪ E) r l
      else 0 := by
  by_cases h : ∃ A, r ∈ A ∧ support A r l = S ∧ weight f k B A r l ≠ 0
  · obtain ⟨A, hr, hs, hw⟩ := h
    rw [ite_eq_left (isolated_of_selected hs (compatible_of_weight f k hr hw))]
    exact support_masks f k hr hw hs
  have hz (T : Finset TV) (ht : r ∈ T ∧ support T r l = S) : weight f k B T r l = 0 :=
    Classical.byContradiction fun hw ↦ h ⟨T, ht.1, ht.2, hw⟩
  rw [Finset.sum_eq_zero (fun T hT ↦ hz T (Finset.mem_filter.mp hT).2)]
  split
  · rename_i hi
    exact (Finset.sum_eq_zero fun E hE ↦ hz _ (isolated_support hi E (Finset.mem_powerset.mp hE))).symm
  · rfl

/-- Sum exterior defects pointwise. No distance from the outer support
other than exclusion from X is required. -/
theorem exterior_product (hr : r ∈ S) (X : Finset TV) (hd : Disjoint X S)
    (B : Finset TV) (l : ReplicaLabels Γ K) :
    ∑ E ∈ X.powerset, weight f k B (S ∪ E) r l =
      (∏ v ∈ X, paired f B l v) *
        ∏ v ∈ Finset.univ \ X, factor f k B S r v (replicaAtSite v l) := by
  let u (v : TV) := unitCoeff v (replicaAtSite v l).1 * unitCoeff v (replicaAtSite v l).2
  let p := paired f B l
  have hp : ∏ v ∈ X, p v = ∏ v ∈ X, (p v - u v + u v) := by simp
  rw [hp, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  let a (v : TV) := factor f k B (S ∪ E) r v (replicaAtSite v l)
  have he := Finset.mem_powerset.mp hE
  have hs (v : TV) (hv : v ∈ X) : v ∉ S := Finset.disjoint_left.mp hd hv
  have hn (v : TV) (hv : v ∈ X) : v ≠ r := fun h ↦ hs v hv (h.symm ▸ hr)
  change (∏ v, a v) = _
  rw [← Finset.prod_sdiff (f := a) (Finset.subset_univ X), mul_comm,
    ← Finset.prod_sdiff (f := a) he, mul_comm (∏ v ∈ X \ E, a v)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [a, factor, ite_eq_right (hn v (he hv)), Finset.mem_union_right S hv, ite_true]
    rfl
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    obtain ⟨hx, hne⟩ := Finset.mem_sdiff.mp hv
    simp only [a, factor, hn v hx, Finset.mem_union, hs v hx, hne, or_self, ite_false, u]
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hne : v ∉ E := fun h ↦ (Finset.mem_sdiff.mp hv).2 (he h)
    simp only [a, factor, Finset.mem_union, hne, or_false]

def exterior (S : Finset TV) := Finset.univ \ halo S

omit [Fact (1 < L)] in
theorem exterior_disjoint (S : Finset TV) : Disjoint (exterior S) S := by
  refine Finset.disjoint_left.mpr fun v hv hs ↦ ?_
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hs)

def resummed (B S : Finset TV) (r : TV) (l : ReplicaLabels Γ K) : ℂ :=
  if Isolated S r l then
    ∏ v, if v ∈ exterior S then paired f B l v else factor f k B S r v (replicaAtSite v l)
  else 0

theorem masks_resummed (hr : r ∈ S) (B : Finset TV) (l : ReplicaLabels Γ K) :
    ∑ A ∈ Finset.univ.filter (fun A ↦ r ∈ A ∧ support A r l = S), weight f k B A r l =
      resummed f k B S r l := by
  rw [mask_total, resummed, exterior_product f k hr (Finset.univ \ halo S) (exterior_disjoint S)]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]
  rfl

theorem det_resummed (hr : r ∈ B) :
    det f k B r = ∑ S ∈ exteriorRootComponents Γ B r, ∑ l, resummed f k B S r l := by
  rw [det_survivors f k B r hr]
  refine Finset.sum_congr rfl fun S hs ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  exact masks_resummed f k ((mem_exteriorRootComponents Γ B r S).mp hs).1 B l

end PEPSProofs.ReadoutBorn.CheckerboardSeven
