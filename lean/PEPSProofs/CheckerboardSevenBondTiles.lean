import PEPSProofs.CheckerboardSevenBondTail
import PEPSProofs.CheckerboardNineFaceCounts

/-! The window is indexed in increasing y, from bottom to top. The four
anchors and the selected sides agree with the oriented D=7 square rule. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow
local notation "atSite" => readoutEightTorusWindowVertex
local notation "word" => readoutEightTorusWord
local notation "halo" => checkerboardSevenFaceHalo (L := L)
open CheckerboardNine (oriented cornerOffset)

/-- Southwest, southeast, northwest and northeast squares. On each square
list the bottom two corners first, then the top two. -/
def tile : Fin 4 → Fin 4 → Fin 9 :=
  ![![0,1,3,4], ![1,2,4,5], ![3,4,6,7], ![4,5,7,8]]

def tileUsed (w : W) (i : Fin 4) : Prop :=
  let v := w ∘ tile i
  (v 0 = 1 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 2 = 1) ∨ (v 2 = 1 ∧ v 3 = 1 ∧ v 1 = 1)

instance (w : W) (i : Fin 4) : Decidable (tileUsed w i) := by
  unfold tileUsed
  infer_instance

def covered (w : W) : Prop := w 4 = 1 ∨ ∃ i, tileUsed w i

instance (w : W) : Decidable (covered w) := by
  unfold covered
  infer_instance

def along (w : W) : Finset (Fin 9) :=
  readoutEightWindowSides.toFinset.filter fun j ↦ ∃ i, tileUsed w i ∧ ∃ k, tile i k = j

theorem tile_offsets (i k : Fin 4) :
    readoutEightWindowPosition (tile i k) =
      readoutEightWindowPosition (tile i 0) + cornerOffset k := by
  revert i k
  decide

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem tile_point (x : TV) (i k : Fin 4) :
    atSite x (tile i k) = atSite x (tile i 0) + readoutEightTorusOffset (cornerOffset k) := by
  unfold readoutEightTorusWindowVertex
  rw [tile_offsets, add_assoc]
  congr 1
  ext <;> simp [readoutEightTorusOffset]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem face_sites (x : TV) :
    checkerboardSevenFaceSites x =
      Finset.univ.image (fun k : Fin 4 ↦ x + readoutEightTorusOffset (cornerOffset k)) := by
  have e : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [e]
  obtain ⟨a, b⟩ := x
  simp [checkerboardSevenFaceSites, cornerOffset, readoutEightTorusOffset, Prod.mk_add_mk]
  rfl

omit [Fact (2 < L)] in
theorem tile_used (S : Finset TV) (x : TV) (i : Fin 4) :
    tileUsed (word S x) i ↔ atSite x (tile i 0) ∈ checkerboardSevenSelectedFaces S := by
  have hit := readoutEight_torusColor_eq_one_iff S
  simp only [tileUsed, Function.comp_apply, readoutEightTorusWord,
    hit, tile_point x i 1, tile_point x i 2, tile_point x i 3,
    checkerboardSevenSelectedFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize atSite x (tile i 0) = a
  obtain ⟨u, v⟩ := a
  simp [cornerOffset, readoutEightTorusOffset, Prod.mk_add_mk]
  rfl

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem tile_center (x : TV) (i : Fin 4) :
    atSite x (tile i 0) + readoutEightTorusOffset (cornerOffset i.rev) = x := by
  have h : ∀ j : Fin 4, tile j j.rev = 4 := by decide
  rw [← tile_point, h, readoutEight_torusWindowVertex_center]

omit [Fact (2 < L)] in
theorem covered_iff (S : Finset TV) (x : TV) :
    covered (word S x) ↔ x ∈ halo S := by
  rw [covered, checkerboardSevenFaceHalo, Finset.mem_union]
  have h : word S x 4 = 1 ↔ x ∈ S := by simp [readoutEightTorusWord]
  rw [h]
  apply or_congr_right
  have ht := tile_used S x
  simp only [ht, Finset.mem_biUnion, face_sites, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi, i.rev, tile_center x i⟩
  rintro ⟨a, ha, k, he⟩
  have hc := tile_center x k.rev
  rw [Fin.rev_rev] at hc
  exact ⟨k.rev, (add_right_cancel (hc.trans he.symm)).symm ▸ ha⟩

omit [Fact (2 < L)] in
theorem along_halo (S : Finset TV) (x : TV) {j : Fin 9} (hj : j ∈ along (word S x)) :
    atSite x j ∈ halo S := by
  obtain ⟨_, i, hi, k, rfl⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, (tile_used S x i).mp hi, ?_⟩)
  rw [face_sites]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (tile_point x i k).symm⟩

theorem along_le_degree (S : Finset TV) (x : TV) :
    (along (word S x)).card ≤ supportDegree Γ (halo S) x := by
  let I := readoutEightWindowSides.toFinset
  have h₄ : ((Γ).neighborFinset x).card = I.card := (torus_degree_four x).trans (by decide)
  have he : (Γ).neighborFinset x = I.image (atSite x) := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_le.trans_eq h₄.symm)
    intro y hy
    obtain ⟨i, hi, e⟩ := readoutEight_torusWindowVertex_contains_adj
      (((Γ).mem_neighborFinset x y).mp hy)
    exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, e⟩
  have hinj : Set.InjOn (atSite x) I := Finset.card_image_iff.mp (by rw [← he, h₄])
  refine Finset.card_le_card_of_injOn (atSite x) ?_ (hinj.mono (Finset.filter_subset _ _))
  intro j hj
  refine Finset.mem_filter.mpr ⟨along_halo S x hj, ((Γ).mem_neighborFinset x _).mp ?_⟩
  rw [he]
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1

theorem blank_tile :
    ¬ covered (fun _ ↦ 2) ∧ (along (fun _ ↦ 2)).card = 0 := by
  decide +kernel

def coreAt (c : Bool) (w : W) : ℝ :=
  if covered w then
    (siteCharge (!c) - 112545 / 2 * (along w).card) / 10000000
  else 0

theorem core_sum (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    coreLog (checkerboardSevenBlack he phase) (halo S) ≤
      ∑ x, coreAt (whiteSite he phase x) (word S x) := by
  let b := checkerboardSevenBlack he phase
  have h (x : TV) : coreAt (whiteSite he phase x) (word S x) =
      if x ∈ halo S then (siteCharge (b x) -
        112545 / 2 * (along (word S x)).card) / 10000000 else 0 := by
    have hmem := covered_iff S x
    simp only [coreAt, hmem, whiteSite, Bool.not_not, b]
  simp_rw [h]
  rw [Fintype.sum_ite_mem, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, coreLog]
  have hle : (∑ x ∈ halo S, ((along (word S x)).card : ℝ)) ≤
      ∑ x ∈ halo S, (supportDegree Γ (halo S) x : ℝ) :=
    Finset.sum_le_sum fun x _ ↦ by exact_mod_cast along_le_degree S x
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hle (by norm_num)) _) (by norm_num)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
