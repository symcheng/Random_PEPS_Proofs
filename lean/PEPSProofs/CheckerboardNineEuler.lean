import PEPSProofs.ReadoutDeletionEightShapeEulerPlanar
import PEPSProofs.ReadoutDeletionEightShapeLeafTariff

/-! Fill single-site holes before applying the sparse torus lift. The resulting seam loss is proportional to n/L. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- The exterior vertices surrounded by the support on all four sides. -/
def isolatedHoles (S : Finset TV) : Finset TV :=
  (neighborhoodRing Γ S).filter fun v ↦ (Γ).neighborFinset v ⊆ S

theorem lift_euler (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected) :
    readoutEightTorusEuler S ≤ 1 + 2 * (S.card : ℝ) / L := by
  let r : S := Classical.choice hS.nonempty
  let R : RootedTorusSupport r.val S.card := ⟨S, r.property, rfl, hS⟩
  obtain ⟨encode, _, hEncode⟩ := exists_injective_torus_box_lift_with_coordinates r.val S.card
  obtain ⟨f, lift, hf, hLost, hCoords, hAdj⟩ := hEncode R
  have he := readoutEight_eulerHole_le_of_planarEuler R (encode R) f lift hf hLost hCoords hAdj
    (readoutEight_planarEuler_add_holes_le (encode R) (by omega) (by omega))
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) he

omit [Fact (2 < L)] in
theorem holes_outside (S : Finset TV) : Disjoint S (isolatedHoles S) := by
  refine Finset.disjoint_left.mpr fun v hv h ↦ ?_
  obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  exact (Finset.mem_sdiff.mp ht).2 hv

omit [Fact (2 < L)] in
theorem filled_connected (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected) :
    ((Γ).induce (↑(S ∪ isolatedHoles S) : Set TV)).Connected := by
  let F := S ∪ isolatedHoles S
  let inclusion : (Γ).induce (S : Set TV) →g (Γ).induce (F : Set TV) :=
    ⟨fun u ↦ ⟨u.val, Finset.mem_union_left _ u.property⟩, fun {_ _} e ↦ e⟩
  let r := Classical.choice hS.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := (Γ).induce (F : Set TV))).mpr
    ⟨inclusion r, ?_⟩
  intro v
  rcases Finset.mem_union.mp v.property with hv | hv
  · exact (hS.preconnected r ⟨v.val, hv⟩).map inclusion
  · obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1
    have hAdj : ((Γ).induce (F : Set TV)).Adj (inclusion ⟨u, hu⟩) v :=
      (SimpleGraph.mem_neighborFinset Γ u v.val).mp (Finset.mem_sdiff.mp h).1
    exact ((hS.preconnected r ⟨u, hu⟩).map inclusion).trans hAdj.reachable

theorem filled_perimeter (S : Finset TV) :
    supportBoundaryCount Γ (S ∪ isolatedHoles S) + 4 * (isolatedHoles S).card =
      supportBoundaryCount Γ S := by
  let T := isolatedHoles S
  have hd : Disjoint S T := holes_outside S
  have hn (x : TV) : ((Γ).neighborFinset x).card = 4 := torus_degree_four x
  have hs (x : TV) (hx : x ∈ T) : (Γ).neighborFinset x ⊆ S := (Finset.mem_filter.mp hx).2
  have hc : ∑ v ∈ T, ((Γ).neighborFinset v ∩ S).card = 4 * T.card := by
    rw [Finset.sum_congr (s₂ := T) (g := fun _ ↦ 4) rfl (fun v hv ↦ by
      rw [Finset.inter_eq_left.mpr (hs v hv), hn])]
    simp [mul_comm]
  have hb : supportBoundaryCount Γ T = 4 * T.card := by
    unfold supportBoundaryCount
    rw [Finset.sum_congr (s₂ := T) (g := fun _ ↦ 4) rfl (fun v hv ↦ by
      rw [Finset.sdiff_eq_self_of_disjoint (hd.mono_left (hs v hv)), hn])]
    simp [mul_comm]
  have h := readoutEight_boundary_union_add_contacts Γ S T hd
  rw [hc, hb] at h
  change supportBoundaryCount Γ (S ∪ T) + 4 * T.card = supportBoundaryCount Γ S
  omega

theorem euler_fill (S : Finset TV) :
    readoutEightTorusEuler S + (isolatedHoles S).card ≤
      readoutEightTorusEuler (S ∪ isolatedHoles S) := by
  let F := S ∪ isolatedHoles S
  have h₁ : ((readoutEightTorusCorners S).card : ℝ) ≤ (readoutEightTorusCorners F).card := by
    exact_mod_cast Finset.card_le_card (show readoutEightTorusCorners S ⊆ readoutEightTorusCorners F by
      intro v hv
      obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ hx, h⟩)
  have h₂ : (F.card : ℝ) = S.card + ((isolatedHoles S).card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint (holes_outside S)
  have h₃ : (supportBoundaryCount Γ F : ℝ) + 4 * (isolatedHoles S).card = supportBoundaryCount Γ S := by
    exact_mod_cast filled_perimeter S
  change _ ≤ readoutEightTorusEuler F
  unfold readoutEightTorusEuler
  linarith only [h₁, h₂, h₃]

theorem filled_size (S : Finset TV) : (S ∪ isolatedHoles S).card ≤ 2 * S.card := by
  have hb : supportBoundaryCount Γ S ≤ 4 * S.card := by
    refine (Finset.sum_le_sum (s := S) (g := fun _ ↦ 4) ?_).trans_eq (by simp [mul_comm])
    intro x _
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (torus_degree_four x)
  rw [Finset.card_union_of_disjoint (holes_outside S)]
  have hp := filled_perimeter S
  omega

/-- A seam-dependent alternative to the constant Euler loss. After
multiplication by the dual coefficient the extra term is absorbed by
the same exponential in n/L as the torus cut. -/
theorem isolated_euler (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected) :
    readoutEightTorusEuler S + (isolatedHoles S).card ≤ 1 + 4 * (S.card : ℝ) / L := by
  refine (euler_fill S).trans ((lift_euler _ (filled_connected S hS)).trans ?_)
  have hf : ((S ∪ isolatedHoles S).card : ℝ) ≤ 2 * S.card := by exact_mod_cast filled_size S
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hf]) (Nat.cast_nonneg _))

end PEPSProofs.ReadoutBorn.CheckerboardNine
