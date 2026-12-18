import PEPSProofs.CheckerboardPercolation
import PEPSProofs.ReadoutDeletionNeighborhoodOrder

/-! The occupation law may vary by vertex. Include the probability of the root
and count each vacant vertex of the outer ring exactly once. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def event (q : V → ℝ) (A E : Finset V) : ℝ :=
  (∏ x ∈ E, q x) * ∏ x ∈ A \ E, (1 - q x)

def siteMass (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → ℝ) (S : Finset V) : ℝ :=
  (∏ x ∈ S, q x) * ∏ x ∈ neighborhoodRing G S, (1 - q x)

omit [Fintype V] in
theorem event_sum (q : V → ℝ) (A : Finset V) :
    ∑ E ∈ A.powerset, event q A E = 1 := by
  simpa only [event, add_sub_cancel, Finset.prod_const_one] using
    (Finset.prod_add q (fun x ↦ 1 - q x) A).symm

theorem event_fiber (q : V → ℝ) {S E : Finset V} {v : V}
    (hv : v ∈ S) (hE : E ⊆ componentExterior G S) :
    event q Finset.univ (insert v (S.erase v ∪ E)) =
      siteMass G q S * event q (componentExterior G S) E := by
  have hSR : Disjoint S (neighborhoodRing G S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxR
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hxR
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hsep (x : V) : x ∉ componentExterior G S ↔ x ∈ S ∨ x ∈ neighborhoodRing G S := by
    rw [← Finset.mem_compl, componentExterior_compl_eq_closedSupport,
      closedSupportNeighborhood, Finset.mem_union]
  have hSE : Disjoint S E := Finset.disjoint_left.mpr fun x hx hxE ↦
    (hsep x).mpr (.inl hx) (hE hxE)
  have hR : Disjoint (neighborhoodRing G S) (componentExterior G S \ E) :=
    Finset.disjoint_left.mpr fun x hx hxE ↦ (hsep x).mpr (.inr hx) (Finset.mem_sdiff.mp hxE).1
  have hd : Finset.univ \ (S ∪ E) = neighborhoodRing G S ∪ (componentExterior G S \ E) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union]
    have hs : x ∈ S → x ∉ neighborhoodRing G S := fun h ↦ Finset.disjoint_left.mp hSR h
    have hsplit := hsep x
    have hext : x ∈ E → x ∈ componentExterior G S := fun h ↦ hE h
    tauto
  rw [← Finset.insert_union, Finset.insert_erase hv, event, siteMass, event, hd,
    Finset.prod_union hSE, Finset.prod_union hR]
  ac_rfl

theorem event_bound (v : V) {q : V → ℝ} (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ T ∈ (Finset.univ.erase v).powerset, event q Finset.univ (insert v T) ≤ 1 := by
  refine le_trans ?_ (event_sum q Finset.univ).le
  refine Finset.sum_le_sum_of_injOn (fun T ↦ insert v T) ?_ ?_ (fun _ _ ↦ le_rfl) ?_
  · intro T hT U hU he
    have h (W : Finset V) (hW : W ∈ (Finset.univ.erase v).powerset) : v ∉ W :=
      fun hv ↦ Finset.notMem_erase _ _ (Finset.mem_powerset.mp hW hv)
    simpa only [Finset.erase_insert (h T hT), Finset.erase_insert (h U hU)] using
      congrArg (fun W : Finset V ↦ W.erase v) he
  · exact fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
  · exact fun _ _ _ ↦ mul_nonneg (Finset.prod_nonneg fun x _ ↦ (hq x).1)
      (Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (hq x).2)

theorem root_mass (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    {q : V → ℝ} (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S ∈ exteriorRootComponents G ∅ v, siteMass G q S ≤ 1 := by
  have hf := congrArg Complex.re (sum_by_exteriorRootComponent G ∅ v
    (fun T ↦ (event q Finset.univ (insert v T) : ℂ)))
  have hn (T : Finset V) : ¬ replicaRootComponent G T v ⊆ ∅ :=
    fun h ↦ Finset.notMem_empty v (h (root_mem_replicaRootComponent G T v))
  simp only [Complex.re_sum, Complex.ofReal_re, hn, not_false_eq_true, Finset.filter_true] at hf
  refine le_trans ?_ (event_bound v hq)
  rw [hf]
  refine le_of_eq (Finset.sum_congr rfl fun S hS ↦ ?_)
  have hv := ((mem_exteriorRootComponents G ∅ v S).mp hS).1
  symm
  refine (Finset.sum_congr rfl fun E hE ↦ event_fiber q hv (G := G)
    (Finset.mem_powerset.mp hE)).trans ?_
  rw [← Finset.mul_sum, event_sum, mul_one]

theorem siteMass_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : V → ℝ} (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (S : Finset V) :
    0 ≤ siteMass G q S :=
  mul_nonneg (Finset.prod_nonneg fun x _ ↦ (hq x).1)
    (Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (hq x).2)

open TNLean.PEPS (TorusVertex torusGraph)

theorem site_sum {L : ℕ} [NeZero L] [Fact (1 < L)] (v : TorusVertex L L) (n : ℕ)
    {q : TorusVertex L L → ℝ} (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S : RootedTorusSupport v n, siteMass (torusGraph L L) q S.val ≤ 1 := by
  refine le_trans ?_ (root_mass (torusGraph L L) v hq)
  refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    ?_ (fun _ _ ↦ le_rfl) (fun S _ _ ↦ siteMass_nonneg _ hq S)
  intro T hT
  obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
  exact CheckerboardProfile.component S

end PEPSProofs.ReadoutBorn.CheckerboardEight
