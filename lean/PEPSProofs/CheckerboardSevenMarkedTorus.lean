import PEPSProofs.CheckerboardSevenMarkedSwap
import PEPSProofs.CheckerboardSevenFaceGrowth
import PEPSProofs.ReadoutComponentFibers

/-! The face halo of ext:thm:checkerboardseven, main.tex 9448–9474.
Index surviving paired-label terms by the existing exterior root supports,
but keep the smaller, selected-face halo for their exterior factors. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph)

variable {L K : ℕ} [NeZero L] [Fact (1 < L)] [NeZero K]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "halo" => checkerboardSevenFaceHalo (L := L)
variable {A B S : Finset (TorusVertex L L)} {r : TorusVertex L L} {l : ReplicaLabels (torusGraph L L) K}

def support (A : Finset TV) (r : TV) (l : ReplicaLabels Γ K) :=
  cluster halo (marked l) r A

theorem support_connected (A : Finset TV) (r : TV) (l : ReplicaLabels Γ K) :
    ((Γ).induce (support A r l : Set TV)).Connected := by
  apply cluster_connected
  · exact fun _ _ h ↦ checkerboardSevenFaceHalo_mono h
  · exact checkerboardSevenFaceHalo_subset_closed
  · exact fun _ _ h ↦ h.choose

theorem support_stable (A : Finset TV) (r : TV) (l : ReplicaLabels Γ K) :
    Stable halo (marked l) r A (support A r l) := by
  exact cluster_stable (fun _ _ h ↦ checkerboardSevenFaceHalo_mono h)

theorem support_exterior (h : ¬support A r l ⊆ B) :
    support A r l ∈ exteriorRootComponents Γ B r := by
  let T := support A r l
  have hr : r ∈ T := (support_stable A r l).1
  refine (mem_exteriorRootComponents Γ B r T).mpr ⟨hr, ?_, h⟩
  have hc := support_connected A r l
  have he : insert r (T.erase r) = T := Finset.insert_erase hr
  ext x
  rw [mem_replicaRootComponent]
  constructor
  · rintro ⟨hx, _⟩
    exact he ▸ hx
  · intro hx
    have hi : (T : Set TV) ⊆ ↑(insert r (T.erase r)) := by rw [he]
    exact ⟨hi hx, (hc.preconnected ⟨r, hr⟩ ⟨x, hx⟩).map
      (SimpleGraph.induceHomOfLE (G := Γ) hi).toHom⟩

/-- The seed square actually touches S outside the ball. The block order
covers precisely the selected-face halo used in the marked expansion. -/
theorem support_seed (hr : r ∈ B) (hout : ¬support A r l ⊆ B) :
    let T := support A r l
    ∃ x ∈ T, x ∉ B ∧ ∃ seed ∈ checkerboardSevenSelectedFaces T,
      x ∈ checkerboardSevenFaceSites seed ∧
        CheckerboardSevenBlockGrowth (checkerboardSevenFaceSites seed) (halo T) := by
  intro T
  have ht : r ∈ T := (support_stable A r l).1
  obtain ⟨x, hx, ho⟩ := Finset.not_subset.mp hout
  have hxr : x ≠ r := fun h ↦ ho (h.symm ▸ hr)
  have hc : 1 < T.card := Finset.one_lt_card.mpr ⟨x, hx, r, ht, hxr⟩
  exact ⟨x, hx, ho, checkerboardSevenBlockGrowth_at_vertex T x hx
    (support_connected A r l).preconnected hc⟩

variable (f k : Coefficients (torusGraph L L) K)

/-- The finite-sum cancellation with no supplied stability or compatibility hypotheses. -/
theorem sum_survivors (hr : r ∈ A) (B : Finset TV) :
    ∑ l, weight f k B A r l =
      ∑ S ∈ exteriorRootComponents Γ B r,
        ∑ l ∈ Finset.univ.filter (fun l ↦ support A r l = S), weight f k B A r l := by
  let P (l : ReplicaLabels Γ K) := support A r l ⊆ B
  have hin : ∑ l ∈ Finset.univ.filter P, weight f k B A r l = 0 :=
    interior_cancel f k (H := halo) (fun _ _ h ↦ checkerboardSevenFaceHalo_mono h) hr B
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P (weight f k B A r), hin, zero_add]
  have hm : ∀ l ∈ Finset.univ.filter (fun l ↦ ¬P l), support A r l ∈ exteriorRootComponents Γ B r :=
    fun _ hl ↦ support_exterior (Finset.mem_filter.mp hl).2
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hout := ((mem_exteriorRootComponents Γ B r S).mp hS).2.2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun he ↦ ⟨fun h ↦ hout (he ▸ h), he⟩⟩

/-- Specialize the free exterior mask formula to the selected faces.
The left side sums over precisely those active masks producing S. -/
theorem support_masks (hr : r ∈ A) (hw : weight f k B A r l ≠ 0) (hs : support A r l = S) :
    ∑ T ∈ Finset.univ.filter (fun T ↦ r ∈ T ∧ support T r l = S), weight f k B T r l =
      ∑ E ∈ (Finset.univ \ halo S).powerset, weight f k B (S ∪ E) r l := by
  have ha : S ⊆ halo S := Finset.subset_union_left
  exact sum_masks (H := halo) (fun _ _ h ↦ checkerboardSevenFaceHalo_mono h) ha hr
    (marked_active (compatible_of_weight f k hr hw)) hs (fun T ↦ weight f k B T r l)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
