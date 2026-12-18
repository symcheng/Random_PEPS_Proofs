import PEPSProofs.CheckerboardEightContact
import PEPSProofs.CheckerboardNinePaid
import PEPSProofs.CheckerboardNineSquare
import PEPSProofs.CheckerboardNineGrowth

/-! An inactive site and a traced path on the same square.
Only the starting constant uses the loose one-contact cost of five. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal ComplexOrder
open CheckerboardNine (Fourth Paid)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem path_start (hD : 8 ≤ D) (P : SeedGraphPath (G := Γ)) :
    Fourth Γ D ∅ (fun _ ↦ 0) Finset.univ ∅ P.sites (nativePathConditionalCost D) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  intro E hE he
  rw [Finset.sdiff_empty] at he ⊢
  refine le_trans ?_ (nativeSeed_weighted_bound P 0 d Finset.univ (Finset.subset_univ _) E hE he)
  exact lintegral_mono fun z ↦ mul_le_mul' le_rfl (CheckerboardNine.trace_le _ _ z)

def startCost (D : ℕ) : ℝ := (625 * nativePathConditionalCost D).toReal + 1

theorem startCost_pos (D : ℕ) : 0 < startCost D := by
  unfold startCost
  positivity

theorem start_le (hD : 8 ≤ D) :
    125 * (nativePathConditionalCost D * 5) ≤ ENNReal.ofReal (startCost D) ^ (4 : ℕ) := by
  have hp : nativePathConditionalCost D < ∞ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
    exact nativePathConditionalCost_finite (by omega)
  have he : 625 * nativePathConditionalCost D ≠ ∞ := (ENNReal.mul_lt_top (by norm_num) hp).ne
  rw [mul_comm (nativePathConditionalCost D), ← mul_assoc, show (125 : ℝ≥0∞) * 5 = 625 by norm_num]
  refine le_trans ?_ (le_self_pow₀ (ENNReal.one_le_ofReal.mpr ?_) (by decide : (4 : ℕ) ≠ 0))
  · exact (ENNReal.ofReal_toReal he).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  · exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem paid_square (hD : 8 ≤ D) (hL : 4 ≤ L) (H : Finset TV) (y : H → Fin 2)
    (B : Finset TV) (P : ReadoutEightPlaquette Γ) (hB : P.a ∉ B) :
    Paid Γ D H y B ∅ P.sites (startCost D) := by
  obtain ⟨hb, hc, hd, hs⟩ := CheckerboardNine.square_order P
  have h0 : D ≠ 0 := by omega
  have last (K : Finset TV) (a : K → Fin 2) (X : Finset TV) :=
    fourth_single hD K a X hd (Finset.mem_insert_self _ _) P.cd.symm
  rw [hs]
  refine ⟨125, nativePathConditionalCost D * 5, ?_, ?_, start_le hD⟩
  · have h₁ := CheckerboardNine.fourth_inactive (G := Γ) h0 H y B P.a hB
    have h₂ := fourth_single hD H y B hb (Finset.mem_singleton_self _) P.ab.symm
    have h₃ := fourth_single hD H y B hc (Finset.mem_insert_self _ _) P.bc.symm
    have hx := Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) h₁ h₂
    have hy := Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) hx h₃
    have hz := Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) hy (last H y B)
    norm_num at hz
    exact hz
  let Q := seedTorusGraphPath hL P.a P.b P.c P.ab P.bc P.ac
  have hq : Q.sites = {P.c, P.b, P.a} := by
    ext x
    simp only [SeedGraphPath.sites, Q, seedTorusGraphPath, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hp := path_start hD Q
  rw [hq] at hp
  exact Fourth.append h0 (Finset.empty_subset _) (Finset.subset_insert _ _) hp
    (last ∅ (fun _ ↦ 0) Finset.univ)

variable [Fact (2 < L)]

theorem start_order (hD : 8 ≤ D) (hL : 4 ≤ L) (H : Finset TV) (y : H → Fin 2)
    (B S : Finset TV) (v : TV) (hv : v ∈ B) (hs : S ∈ exteriorRootComponents Γ B v) :
    let W := closedSupportNeighborhood Γ S
    ∃ (P : ReadoutEightPlaquette Γ) (T : Finset TV) (order : ReadoutEightCoreOrder Γ P.sites T),
      P.a ∈ S ∧ P.b ∈ S ∧ P.a ∉ B ∧ Paid Γ D H y B ∅ P.sites (startCost D) ∧
      S ⊆ P.sites ∪ T ∧ P.sites ∪ T ⊆ W ∧ Disjoint P.sites T ∧
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 ∧
      ∀ u ∈ W \ (P.sites ∪ T), readoutEightEarlierDegree Γ W u = 1 := by
  intro W
  obtain ⟨hvS, _, hout⟩ := (mem_exteriorRootComponents _ _ _ _).mp hs
  obtain ⟨u, hu, hub⟩ := Finset.not_subset.mp hout
  have huv : u ≠ v := fun h ↦ hub (h.symm ▸ hv)
  let _ : Nontrivial S := ⟨⟨⟨u, hu⟩, ⟨v, hvS⟩, fun h ↦ huv (congrArg Subtype.val h)⟩⟩
  have hc := connected_of_mem_exteriorRootComponents _ hs
  obtain ⟨w, hadj⟩ := hc.preconnected.exists_adj_of_nontrivial (⟨u, hu⟩ : S)
  obtain ⟨P, ha, hb, _⟩ := readoutEight_torus_seed_plaquette S hu w.property hadj
  have hx : P.a ∈ S := ha.symm ▸ hu
  have hy : P.b ∈ S := hb.symm ▸ w.property
  have he : P.a ∉ B := by rwa [ha]
  obtain ⟨T, order, ht⟩ := CheckerboardNine.after_square S hc P hx hy
  exact ⟨P, T, order, hx, hy, he, paid_square hD hL H y B P he, ht⟩

end PEPSProofs.ReadoutBorn.CheckerboardEight
