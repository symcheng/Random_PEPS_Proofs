import PEPSProofs.CheckerboardNineFourth
import PEPSProofs.ReadoutDeletionEightPlanTorusPlaquette
import PEPSProofs.ReadoutSeedNativeTorus
import PEPSProofs.ReadoutDeletionWideStep

/-! The direct ball and full denominators start at different blocks of one occupied square. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem square_order (P : ReadoutEightPlaquette G) :
    P.b ∉ ({P.a} : Finset V) ∧ P.c ∉ ({P.b, P.a} : Finset V) ∧
    P.d ∉ ({P.c, P.b, P.a} : Finset V) ∧ P.sites = {P.d, P.c, P.b, P.a} := by
  have h₁ := (G.ne_of_adj P.ab).symm
  have h₂ := (G.ne_of_adj P.bc).symm
  have h₃ := (G.ne_of_adj P.cd).symm
  refine ⟨by simp [h₁], by simp [h₂, P.ac.symm],
    by simp [h₃, P.bd.symm, G.ne_of_adj P.da], ?_⟩
  ext x
  simp only [ReadoutEightPlaquette.sites, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem ball_square (hD : 9 ≤ D) (H : Finset V) (y : H → Fin 2)
    (B : Finset V) (P : ReadoutEightPlaquette G) (hB : P.a ∉ B) :
    Fourth G D H y B ∅ P.sites 64 := by
  obtain ⟨hb, hc, hd, hs⟩ := square_order P
  have h0 : D ≠ 0 := by omega
  have h₁ := fourth_inactive (G := G) h0 H y B P.a hB
  have h₂ := fourth_single hD H y B hb (Finset.mem_singleton_self _) P.ab.symm
  have h₃ := fourth_single hD H y B hc (Finset.mem_insert_self _ _) P.bc.symm
  have h₄ := fourth_single hD H y B hd (Finset.mem_insert_self _ _) P.cd.symm
  have hx := Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) h₁ h₂
  have hy := Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) hx h₃
  rw [hs]
  have hz := Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) hy h₄
  norm_num at hz
  exact hz

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem trace_square (hD : 9 ≤ D) (hL : 4 ≤ L) (P : ReadoutEightPlaquette Γ) :
    Fourth Γ D ∅ (fun _ ↦ 0) Finset.univ ∅ P.sites (nativePathConditionalCost D * 4) := by
  let Q := seedTorusGraphPath hL P.a P.b P.c P.ab P.bc P.ac
  have hq : Q.sites = {P.c, P.b, P.a} := by
    ext x
    simp only [SeedGraphPath.sites, Q, seedTorusGraphPath, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hp := fourth_path hD Q
  obtain ⟨_, _, hd, hs⟩ := square_order P
  have ht := fourth_single hD ∅ (fun _ ↦ 0) Finset.univ hd (Finset.mem_insert_self _ _) P.cd.symm
  rw [hq] at hp
  rw [hs]
  exact Fourth.append (by omega) (Finset.empty_subset _) (Finset.subset_insert _ _) hp ht

theorem exterior_square (hD : 9 ≤ D) (hL : 4 ≤ L) (H : Finset TV) (y : H → Fin 2)
    (B S : Finset TV) (v : TV) (hv : v ∈ B) (hs : S ∈ exteriorRootComponents Γ B v) :
    ∃ P : ReadoutEightPlaquette Γ, P.a ∈ S ∧ P.b ∈ S ∧ P.a ∉ B ∧
      P.sites ⊆ closedSupportNeighborhood Γ S ∧
      Fourth Γ D H y B ∅ P.sites 64 ∧
      Fourth Γ D ∅ (fun _ ↦ 0) Finset.univ ∅ P.sites (nativePathConditionalCost D * 4) := by
  obtain ⟨hvS, _, hout⟩ := (mem_exteriorRootComponents _ _ _ _).mp hs
  obtain ⟨u, hu, hub⟩ := Finset.not_subset.mp hout
  have huv : u ≠ v := fun h ↦ hub (h.symm ▸ hv)
  let _ : Nontrivial S := ⟨⟨⟨u, hu⟩, ⟨v, hvS⟩, fun h ↦ huv (congrArg Subtype.val h)⟩⟩
  have hc := connected_of_mem_exteriorRootComponents _ hs
  obtain ⟨w, hadj⟩ := hc.preconnected.exists_adj_of_nontrivial (⟨u, hu⟩ : S)
  obtain ⟨P, ha, hb, hp⟩ := readoutEight_torus_seed_plaquette S hu w.property hadj
  have he : P.a ∉ B := by rwa [ha]
  exact ⟨P, ha.symm ▸ hu, hb.symm ▸ w.property, he, hp, ball_square hD H y B P he,
    trace_square hD hL P⟩

def seedCost (D : ℕ) : ℝ := (64 * (nativePathConditionalCost D * 4)).toReal + 1

theorem seedCost_pos (D : ℕ) : 0 < seedCost D := by
  unfold seedCost
  positivity

theorem seed_le (hD : 9 ≤ D) :
    64 * (nativePathConditionalCost D * 4) ≤ ENNReal.ofReal (seedCost D) ^ (4 : ℕ) := by
  have hp : nativePathConditionalCost D < ∞ := by
    cases D with
    | zero => omega
    | succ n => exact nativePathConditionalCost_finite (by omega)
  have he : 64 * (nativePathConditionalCost D * 4) ≠ ∞ :=
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hp (by norm_num))).ne
  refine le_trans ?_ (le_self_pow₀ (ENNReal.one_le_ofReal.mpr ?_) (by decide : (4 : ℕ) ≠ 0))
  · exact (ENNReal.ofReal_toReal he).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  · exact le_add_of_nonneg_left ENNReal.toReal_nonneg

end PEPSProofs.ReadoutBorn.CheckerboardNine
