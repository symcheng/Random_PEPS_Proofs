import PEPSProofs.CheckerboardEightSingleton

/-! Combine blocks using the number of sites in the permitted color K.
The two-site moment is isolated as an explicit assumption. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open FrontierFive.Cut
open CheckerboardNine (Fourth Paid)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ} {H K R A B : Finset V} {y : H → Fin 2}

theorem paid_empty (hD : D ≠ 0) (H : Finset V) (y : H → Fin 2) (B R : Finset V) :
    Paid G D H y B R R 1 := by
  have h (M : Finset V) (a : M → Fin 2) (X : Finset V) : Fourth G D M a X R R 1 := by
    intro E _ _
    rw [one_mul]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) hD (by decide) M a] with z hz
    rw [CheckerboardDirect.factor_eq]
    simp [div_self (hz _).ne']
  exact ⟨1, 1, h H y B, h ∅ (fun _ ↦ 0) Finset.univ, by simp⟩

attribute [local instance] ReadoutGraphDimer.endpointClosedFintype

/-- Conditional fourth moments at an ordinary dimer. The reference is always fully traced. -/
def DimerBound (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (H K : Finset V)
    (y : H → Fin 2) (B : Finset V) : Prop :=
  ∀ (R : Finset V) (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ 3 →
    Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i →
    Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j →
    (∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R) →
    Disjoint R P.sites →
    Paid G D H y B R (R ∪ P.sites) (blockFee 2 (i + j + 1) (P.sites ∩ K).card)

theorem ordinary_block (hD : 8 ≤ D) (hHK : H ⊆ K) (hd : DimerBound G D H K y B)
    (block : ReadoutEightCoreBlock G R A) (hr : Disjoint R A)
    (hs : block.tally.seedPairs = 0) (ht : block.tally.startupSingles = 0) :
    Paid G D H y B R (R ∪ A)
      (blockFee block.tally.ordinarySites block.tally.ordinaryEdges (A ∩ K).card) := by
  cases block with
  | seed => simp [ReadoutEightCoreBlock.tally] at hs
  | startup => simp [ReadoutEightCoreBlock.tally] at ht
  | singleton v F hF hi hj =>
    exact paid_single hD hHK y B v (Finset.disjoint_singleton_right.mp hr) F hF hi hj
  | dimer P F i j hi hij hj ha hb hf =>
    exact hd R P F i j hi hij hj ha hb hf hr

theorem ordinary_order (hD : 8 ≤ D) (hHK : H ⊆ K) (hd : DimerBound G D H K y B)
    (order : ReadoutEightCoreOrder G R A) (hr : Disjoint R A)
    (hs : order.tally.seedPairs = 0) (ht : order.tally.startupSingles = 0) :
    Paid G D H y B R (R ∪ A)
      (blockFee order.tally.ordinarySites order.tally.ordinaryEdges (A ∩ K).card) := by
  induction order with
  | done R =>
    simpa [ReadoutEightCoreOrder.tally, blockFee, logFee] using paid_empty (G := G) (by omega : D ≠ 0) H y B R
  | @step R U T block hut tail ih =>
    simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add] at hs ht ⊢
    obtain ⟨hu, ht'⟩ := Finset.disjoint_union_right.mp hr
    have h₁ := ordinary_block hD hHK hd block hu (by omega) (by omega)
    have h₂ := ih (Finset.disjoint_union_left.mpr ⟨ht', hut⟩) (by omega) (by omega)
    have hm : ((U ∪ T) ∩ K).card = (U ∩ K).card + (T ∩ K).card := by
      rw [Finset.union_inter_distrib_right]
      exact Finset.card_union_of_disjoint (hut.mono Finset.inter_subset_left Finset.inter_subset_left)
    rw [hm, ← block_add, ← Finset.union_assoc]
    exact h₁.append (by omega) Finset.subset_union_left Finset.subset_union_left h₂
      (Real.exp_pos _).le

theorem core_price (K : Finset V) (order : ReadoutEightCoreOrder G R A)
    (hr : Disjoint R A) (ha : order.allPredecessors) (hg : ∀ v, G.degree v = 4)
    (hs : order.tally.seedPairs = 0) (ht : order.tally.startupSingles = 0) :
    blockFee order.tally.ordinarySites order.tally.ordinaryEdges (A ∩ K).card ≤
      blockFee (R ∪ A).card (readoutEightInducedEdgeCount G (R ∪ A)) ((R ∪ A) ∩ K).card := by
  have hp : supportBoundaryCount G R + 2 * readoutEightInducedEdgeCount G R = 4 * R.card := by
    calc
      _ = ∑ v ∈ R, G.degree v := supportBoundaryCount_add_twice_internal G R
      _ = _ := by simp [hg, Nat.mul_comm]
  have he := order.inducedEdgeCount_le (fun v ↦ (hg v).le) ha
  have hn := order.tally_sites
  simp only [ReadoutEightCoreTally.startupSites, hs, ht] at he hn
  have hx : readoutEightInducedEdgeCount G (R ∪ A) ≤ 2 * R.card + order.tally.ordinaryEdges := by omega
  have hy : (R ∪ A).card = R.card + order.tally.ordinarySites := by
    rw [Finset.card_union_of_disjoint hr]
    omega
  have hm : (A ∩ K).card ≤ ((R ∪ A) ∩ K).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right Finset.subset_union_right)
  apply Real.exp_le_exp.mpr
  unfold logFee
  rw [hy]
  push_cast
  have he' := Nat.cast_le (α := ℝ) |>.mpr hx
  push_cast at he'
  linarith only [he', (Nat.cast_le (α := ℝ)).mpr hm, Nat.cast_nonneg (α := ℝ) R.card]

end PEPSProofs.ReadoutBorn.CheckerboardEight
