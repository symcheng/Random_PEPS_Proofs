import PEPSProofs.CheckerboardNinePaid

/-! Charge the common sequence after the square. Only the two-site integral is an input. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder
open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

def blockFee (n e m : ℕ) : ℝ :=
  (1032409 / 1000000 : ℝ) ^ n * (1013760 / 1000000 : ℝ) ^ (2 * (n : ℝ) - e) *
    (1023791 / 1000000 : ℝ) ^ m

theorem block_add (n e m n' e' m' : ℕ) :
    blockFee n e m * blockFee n' e' m' = blockFee (n+n') (e+e') (m+m') := by
  unfold blockFee
  push_cast
  rw [show 2 * ((n : ℝ) + n') - (e + (e' : ℝ)) =
    (2 * (n : ℝ) - e) + (2 * (n' : ℝ) - e') by ring,
    Real.rpow_add (by norm_num), pow_add, pow_add]
  ring

theorem block_single {i : ℕ} (hi : 2 ≤ i) (m : ℕ) : blockFee 1 i m = corePrice i m := by
  unfold blockFee corePrice
  rw [pow_one, Nat.cast_one, mul_one, ← neg_sub, Real.rpow_neg (by norm_num),
    show (i : ℝ) - 2 = ↑(i - 2) by rw [Nat.cast_sub hi, Nat.cast_ofNat], Real.rpow_natCast, div_eq_mul_inv (1032409 / 1000000 : ℝ)]

attribute [local instance] ReadoutGraphDimer.endpointClosedFintype

/-- Conditional fourth moments at an ordinary dimer. The reference is always fully traced. -/
def DimerBound (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (H : Finset V)
    (y : H → Fin 2) (B : Finset V) : Prop :=
  ∀ (R : Finset V) (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ 3 →
    Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i →
    Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j →
    (∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R) →
    Disjoint R P.sites →
    Paid G D H y B R (R ∪ P.sites) (blockFee 2 (i + j + 1) (P.sites ∩ H).card)

variable {H : Finset V} {y : H → Fin 2} {B R A : Finset V}

theorem ordinary_block (hD : 9 ≤ D) (hd : DimerBound G D H y B)
    (block : ReadoutEightCoreBlock G R A) (hr : Disjoint R A)
    (hs : block.tally.seedPairs = 0) (ht : block.tally.startupSingles = 0) :
    Paid G D H y B R (R ∪ A)
      (blockFee block.tally.ordinarySites block.tally.ordinaryEdges (A ∩ H).card) := by
  cases block with
  | seed => simp [ReadoutEightCoreBlock.tally] at hs
  | startup => simp [ReadoutEightCoreBlock.tally] at ht
  | singleton v F hF hi hj =>
    simp only [ReadoutEightCoreBlock.tally, block_single hi]
    exact paid_single hD H y B v (Finset.disjoint_singleton_right.mp hr) F hF hi hj
  | dimer P F i j hi hij hj ha hb hf =>
    exact hd R P F i j hi hij hj ha hb hf hr

theorem ordinary_order (hD : 9 ≤ D) (hd : DimerBound G D H y B)
    (order : ReadoutEightCoreOrder G R A) (hr : Disjoint R A)
    (hs : order.tally.seedPairs = 0) (ht : order.tally.startupSingles = 0) :
    Paid G D H y B R (R ∪ A)
      (blockFee order.tally.ordinarySites order.tally.ordinaryEdges (A ∩ H).card) := by
  induction order with
  | done R =>
    simpa [ReadoutEightCoreOrder.tally, blockFee] using paid_empty (G := G) hD H y B R
  | @step R U T block hut tail ih =>
    simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add] at hs ht ⊢
    obtain ⟨hu, ht'⟩ := Finset.disjoint_union_right.mp hr
    have h₁ := ordinary_block hD hd block hu (by omega) (by omega)
    have h₂ := ih (Finset.disjoint_union_left.mpr ⟨ht', hut⟩) (by omega) (by omega)
    have hm : ((U ∪ T) ∩ H).card = (U ∩ H).card + (T ∩ H).card := by
      rw [Finset.union_inter_distrib_right]
      exact Finset.card_union_of_disjoint (hut.mono Finset.inter_subset_left Finset.inter_subset_left)
    rw [hm, ← block_add, ← Finset.union_assoc]
    exact h₁.append (by omega) Finset.subset_union_left Finset.subset_union_left h₂
      (by unfold blockFee; positivity)

theorem ordinary_perimeter (H : Finset V) (order : ReadoutEightCoreOrder G R A)
    (hr : Disjoint R A) (ha : order.allPredecessors) (hg : ∀ v, G.degree v = 4)
    (hs : order.tally.seedPairs = 0) (ht : order.tally.startupSingles = 0) :
    blockFee order.tally.ordinarySites order.tally.ordinaryEdges (A ∩ H).card ≤
      (1032409 / 1000000 : ℝ) ^ (R ∪ A).card *
        (1013760 / 1000000 : ℝ) ^ ((supportBoundaryCount G (R ∪ A) : ℝ) / 2) *
        (1023791 / 1000000 : ℝ) ^ ((R ∪ A) ∩ H).card := by
  have hp (C : Finset V) :
      supportBoundaryCount G C + 2 * readoutEightInducedEdgeCount G C = 4 * C.card := by
    calc
      _ = ∑ v ∈ C, G.degree v := supportBoundaryCount_add_twice_internal G C
      _ = _ := by simp [hg, Nat.mul_comm]
  have he := order.inducedEdgeCount_le (fun v ↦ (hg v).le) ha
  have hn := order.tally_sites
  simp only [ReadoutEightCoreTally.startupSites, hs, ht] at he hn
  have hx : 4 * order.tally.ordinarySites ≤
      supportBoundaryCount G (R ∪ A) + 2 * order.tally.ordinaryEdges := by
    have := hp R
    have := hp (R ∪ A)
    have := Finset.card_union_of_disjoint hr
    omega
  have hj : 2 * (order.tally.ordinarySites : ℝ) - order.tally.ordinaryEdges ≤
      (supportBoundaryCount G (R ∪ A) : ℝ) / 2 := by
    have hx' : 4 * (order.tally.ordinarySites : ℝ) ≤
        supportBoundaryCount G (R ∪ A) + 2 * (order.tally.ordinaryEdges : ℝ) := by exact_mod_cast hx
    linarith
  have hn' : order.tally.ordinarySites ≤ (R ∪ A).card :=
    le_trans (by omega : order.tally.ordinarySites ≤ A.card) (Finset.card_le_card Finset.subset_union_right)
  have hm : (A ∩ H).card ≤ ((R ∪ A) ∩ H).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right Finset.subset_union_right)
  unfold blockFee
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) hn')
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hj) (by positivity) (by positivity))
    (pow_le_pow_right₀ (by norm_num) hm) (by positivity) (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardNine
