import PEPSProofs.BiasConstantFrontLinks
import PEPSProofs.BiasConstantFrontGeometry
import PEPSProofs.BiasConstantFrontDiscount

/-! Forced contacts with the two sides of a square on the torus. -/

open SimpleGraph PEPSProofs.ReadoutBorn

noncomputable section

namespace PEPSProofs.BiasConstant.Front

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {P R : Finset (TorusVertex L L)} {y : TorusVertex L L}

omit [Fact (2 < L)] in
/-- A square at the chosen site. Its opposite vertex is already exposed
or rejected, unless the two steps point in opposite directions. -/
theorem square_contact {p z : TV} (hp : p ∈ (TG).neighborFinset y ∩ P)
    (hz : z ∈ opened TG P R y) (hne : z + p - y ≠ y) :
    z + p - y ∈ (TG).neighborFinset z ∩ ((front TG P R).erase y ∪ R) := by
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_inter.mp hz
  obtain ⟨h₁,h₂⟩ := front_square (((TG).mem_neighborFinset _ _).mp hz₁)
    (((TG).mem_neighborFinset _ _).mp hp₁)
  refine Finset.mem_inter.mpr ⟨((TG).mem_neighborFinset _ _).mpr h₁, ?_⟩
  by_cases hr : z + p - y ∈ R
  · exact Finset.mem_union_right _ hr
  refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, mem_front.mpr ⟨?_,hr,p,hp₂,h₂.symm⟩⟩)
  exact fun h ↦ (mem_unseen.mp hz₂).2.2 _ h h₁

omit [Fact (2 < L)] in
theorem corner_degree {z : TV} (hz : z ∈ opened TG P R y) :
    deg TG P y - 1 ≤ deg TG ((front TG P R).erase y ∪ R) z := by
  let A := (TG).neighborFinset y ∩ P
  let B := (TG).neighborFinset z ∩ ((front TG P R).erase y ∪ R)
  have hi : Function.Injective (fun p : TV ↦ z + p - y) :=
    fun _ _ h ↦ add_left_cancel (sub_left_inj.mp h)
  have h : A.image (fun p ↦ z + p - y) ⊆ insert y B := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr (square_contact hp hz))
  have hc := (Finset.card_le_card h).trans (Finset.card_insert_le y B)
  rw [Finset.card_image_of_injective _ hi] at hc
  exact Nat.sub_le_iff_le_add.mpr hc

omit [Fact (2 < L)] in
theorem corner_seen (hy : y ∈ front TG P R) :
    (opened TG P R y).card - 1 ≤
      (seen TG (opened TG P R y) ((front TG P R).erase y ∪ R)).card := by
  obtain ⟨_,_,p,hp,ha⟩ := mem_front.mp hy
  let W := opened TG P R y
  let B := seen TG W ((front TG P R).erase y ∪ R)
  have hi : Function.Injective (fun z : TV ↦ z + p - y) :=
    fun _ _ h ↦ add_right_cancel (sub_left_inj.mp h)
  have h : W.image (fun z ↦ z + p - y) ⊆ insert y B := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hn ↦ ?_)
    have hh := Finset.mem_inter.mp (square_contact
      (Finset.mem_inter.mpr ⟨((TG).mem_neighborFinset y p).mpr ha,hp⟩) hz hn)
    exact (mem_seen TG).mpr ⟨hh.2,z,hz,(((TG).mem_neighborFinset _ _).mp hh.1).symm⟩
  have hc := (Finset.card_le_card h).trans (Finset.card_insert_le y B)
  rw [Finset.card_image_of_injective _ hi] at hc
  exact Nat.sub_le_iff_le_add.mpr hc

omit [Fact (2 < L)] in
theorem forced_le (hy : y ∈ front TG P R) :
    let W := opened TG P R y
    let F := (front TG P R).erase y
    forced (deg TG P y) W.card ≤ links TG W F + links TG W R := by
  intro W F
  have hd : Disjoint F R := Finset.disjoint_left.mpr fun _ h ↦
    (mem_front.mp (Finset.mem_erase.mp h).2).2.1
  rw [links_comm TG W F, links_comm TG W R, ← links_union TG _ hd, links_comm]
  refine max_le ((corner_seen hy).trans (seen_le TG W (F ∪ R))) ?_
  have hs := Finset.sum_le_sum (s := W) (fun _ h ↦ corner_degree h)
  simpa only [Finset.sum_const, smul_eq_mul, links] using hs

omit [Fact (2 < L)] in
theorem fresh_le (hL : 4 ≤ L) (hy : y ∈ front TG P R) :
    let W := opened TG P R y
    let F := (front TG P R).erase y
    (fresh TG F W (unseen TG P R \ W)).card ≤ W.card + 2 := by
  intro W F
  obtain ⟨_,_,p,hp,ha⟩ := mem_front.mp hy
  apply front_fresh_le hL y p ha W _ Finset.inter_subset_left
  intro m hm
  obtain ⟨h,had⟩ := (mem_seen TG).mp (Finset.mem_sdiff.mp hm).1
  have hn := (Finset.mem_sdiff.mp h).1
  refine ⟨fun e ↦ Finset.disjoint_left.mp (front_disjoint_unseen TG P R) hy (e ▸ hn),
    fun h ↦ (mem_unseen.mp hn).2.2 p hp h.symm, ?_⟩
  obtain ⟨z,hz,hzm⟩ := had
  exact ⟨z,hz,hzm.symm⟩

omit [Fact (2 < L)] in
theorem opened_links (hL : 4 ≤ L) (hy : y ∈ front TG P R) :
    let W := opened TG P R y
    let F := (front TG P R).erase y
    links TG W P = 0 ∧ links TG W W = 0 ∧ links TG W (insert y P) = W.card ∧
      Disjoint F W := by
  intro W F
  have zero : links TG W P = 0 := links_zero TG fun _ hz ↦
    (mem_unseen.mp (Finset.mem_inter.mp hz).2).2.2
  refine ⟨zero, links_zero TG ?_, ?_, (front_disjoint_unseen TG P R).mono
    (Finset.erase_subset _ _) Finset.inter_subset_right⟩
  · exact fun _ hz _ hw ↦ front_independent hL
      (((TG).mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz).1)
      (((TG).mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)
  · rw [links_comm, links_insert TG W (mem_front.mp hy).1, links_comm TG P W, zero,
      Nat.add_zero, deg, Finset.inter_eq_right.mpr (show W ⊆ _ from Finset.inter_subset_left)]

theorem reach_le (hL : 4 ≤ L) (hd : Disjoint P R) (hy : y ∈ front TG P R) :
    let W := opened TG P R y
    let F := (front TG P R).erase y
    let U := unseen TG P R \ W
    reach (deg TG P y) W.card ≤ links TG W F + links TG W R +
      (links TG W U - (fresh TG F W U).card) := by
  intro W F U
  obtain ⟨_,hz,hw,hfw⟩ := opened_links hL hy
  have hd' : Disjoint (insert y P) R := Finset.disjoint_insert_left.mpr
    ⟨(mem_front.mp hy).2.1,hd⟩
  have he : links TG W (insert y P) + links TG W (front TG (insert y P) R) +
      links TG W R + links TG W (unseen TG (insert y P) R) = W.card * 4 := by
    simp only [links, ← Finset.sum_add_distrib, sum_degrees TG hd', torus_degree_four,
      Finset.sum_const, smul_eq_mul]
  have h1 : links TG W (front TG (insert y P) R) = links TG W F := by
    rw [front_accept, links_comm TG W, links_union TG W hfw, hz, Nat.add_zero, links_comm]
  rw [h1, hw, unseen_accept hy] at he
  have hf : (fresh TG F W U).card ≤ W.card + 2 := fresh_le hL hy
  change W.card + links TG W F + links TG W R + links TG W U = W.card * 4 at he
  unfold reach
  omega

end PEPSProofs.BiasConstant.Front
