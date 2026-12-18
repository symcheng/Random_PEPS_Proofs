import PEPSProofs.AmplitudeFinitePowersFactor

/-! Transport connected patch variables along a graph embedding. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable (f : G ↪g H) (A B : Finset V)

/-- Restrict a full graph embedding to a patch and its exact image. -/
def patchIso : G.induce (A : Set V) ≃g H.induce (A.map f.toEmbedding : Set W) where
  toEquiv := Finset.equivMap f.toEmbedding A
  map_rel_iff' := by
    intro x y
    exact f.map_rel_iff

theorem subset_map_witness {α β : Type*} (e : α ↪ β) {S : Finset α} {T : Finset β}
    (h : T ⊆ S.map e) : ∃ U ⊆ S, U.map e = T := by
  classical
  simp only [Finset.map_eq_image] at h ⊢
  exact Finset.subset_image_iff.mp h

theorem closedIn_map_iff :
    ClosedIn H (A.map f.toEmbedding) (B.map f.toEmbedding) ↔ ClosedIn G A B := by
  constructor
  · intro h x hx y hy hxy
    exact (Finset.mem_map' f.toEmbedding).mp
      (h _ ((Finset.mem_map' _).mpr hx) _ ((Finset.mem_map' _).mpr hy) (f.map_rel_iff.mpr hxy))
  · intro h u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_map' _).mpr (h x hx y hy (f.map_rel_iff.mp huv))

theorem map_mem_patches_iff :
    B.map f.toEmbedding ∈ patches H (A.map f.toEmbedding) ↔ B ∈ patches G A := by
  rw [mem_patches, mem_patches, Finset.map_subset_map, closedIn_map_iff,
    ← (patchIso f B).connected_iff]

theorem patches_map :
    patches H (A.map f.toEmbedding) =
      (patches G A).map (Finset.mapEmbedding f.toEmbedding).toEmbedding := by
  ext U
  constructor
  · intro hu
    obtain ⟨B, _, rfl⟩ := subset_map_witness _ (mem_patches.mp hu).1
    exact Finset.mem_map.mpr ⟨B, (map_mem_patches_iff f A B).mp hu, rfl⟩
  · intro hu
    obtain ⟨B, hb, rfl⟩ := Finset.mem_map.mp hu
    exact (map_mem_patches_iff f A B).mpr hb

theorem map_noIsolated_iff :
    (∀ u ∈ A.map f.toEmbedding, ∃ v ∈ A.map f.toEmbedding, H.Adj u v) ↔
      (∀ x ∈ A, ∃ y ∈ A, G.Adj x y) := by
  constructor
  · intro h x hx
    obtain ⟨v, hv, e⟩ := h _ ((Finset.mem_map' _).mpr hx)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨y, hy, f.map_rel_iff.mp e⟩
  · intro h u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, e⟩ := h x hx
    exact ⟨_, (Finset.mem_map' _).mpr hy, f.map_rel_iff.mpr e⟩

variable [Fintype V] [Fintype W] {w : Finset V → ℕ} {w' : Finset W → ℕ}

theorem familyWeight_map (hw : ∀ S, w' (S.map f.toEmbedding) = w S) :
    familyWeight H w' (A.map f.toEmbedding) = familyWeight G w A := by
  rw [familyWeight_patches, patches_map, Finset.sum_map, familyWeight_patches]
  exact Finset.sum_congr rfl fun S _ ↦ hw S

def patchRename (f : G ↪g H) : MvPolynomial (Finset V) ℚ →+* MvPolynomial (Finset W) ℚ :=
  (MvPolynomial.rename (Finset.map f.toEmbedding)).toRingHom

theorem familyVariables_map :
    patchRename f (familyVariables G A) = familyVariables H (A.map f.toEmbedding) := by
  rw [familyVariables_patches, familyVariables_patches, patches_map, Finset.prod_map, map_prod]
  exact Finset.prod_congr rfl fun S _ ↦ MvPolynomial.rename_X (Finset.map f.toEmbedding) S

variable [LinearOrder V] [LinearOrder W] [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem hardCore_map (hw : ∀ S, w' (S.map f.toEmbedding) = w S) :
    (hardCore G A w).map (patchRename f) = hardCore H (A.map f.toEmbedding) w' := by
  unfold hardCore
  rw [Polynomial.map_sum]
  refine Finset.sum_bij (fun S _ ↦ S.map f.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.map_subset_map,
      map_noIsolated_iff] at hS ⊢
    exact hS
  · exact fun _ _ _ _ he ↦ Finset.map_injective _ he
  · intro T hT
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hT
    obtain ⟨S, hS, rfl⟩ := subset_map_witness _ (Finset.mem_powerset.mp hs)
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,
      (map_noIsolated_iff f S).mp ht⟩, rfl⟩
  · intro S _
    rw [Polynomial.map_monomial, familyWeight_map f S hw, familyVariables_map]

end PEPSProofs.AmplitudeFinitePowers
