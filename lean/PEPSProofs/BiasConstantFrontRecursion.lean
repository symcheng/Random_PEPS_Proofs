import PEPSProofs.BiasConstantFrontSets
import PEPSProofs.BiasConstantShapeStep

/-! A direct fixed-size contour bound for `bias:prop:partialsix` in the
proof of `bias:thm:constant`. At each step a boundary site is either
rejected or accepted. Every compatible rooted support follows one branch. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

/-- A potential paying for the terminal shape and the two possible
decisions at each boundary site. -/
def FrontBound (L : ℕ) [NeZero L] [Fact (1 < L)] : Prop :=
  ∃ H : Finset (TorusVertex L L) → Finset (TorusVertex L L) → ℝ,
    (∀ P R, 0 ≤ H P R) ∧
    (∀ v, H {v} ∅ ≤ 100) ∧
    (∀ P R, Disjoint P R → front (torusGraph L L) P R = ∅ → scaledShape P ≤ H P R) ∧
    (∀ P R, Disjoint P R → ∀ y ∈ front (torusGraph L L) P R,
      H P (insert y R) + H (insert y P) R ≤ H P R)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- A walk inside a compatible support cannot exit P once the front is empty. -/
private theorem closed_front_eq {v : TorusVertex L L} {n : ℕ}
    {P R : Finset (TorusVertex L L)} (hv : v ∈ P) (hf : front (torusGraph L L) P R = ∅)
    (S : RootedTorusSupport v n) (hp : P ⊆ S.val) (hr : Disjoint S.val R) :
    S.val = P := by
  have stay {a b : S.val} (w : ((torusGraph L L).induce (S.val : Set _)).Walk a b) :
      a.val ∈ P → b.val ∈ P := by
    induction w with
    | nil => exact id
    | @cons x y _ h _ ih =>
      intro hx
      apply ih
      by_contra hy
      have hadj : (torusGraph L L).Adj x.val y.val := h
      have hmem : y.val ∈ front (torusGraph L L) P R :=
        mem_front.mpr ⟨hy, Finset.disjoint_left.mp hr y.property, x.val, hx, hadj.symm⟩
      rw [hf] at hmem
      exact Finset.notMem_empty _ hmem
  refine Finset.Subset.antisymm ?_ hp
  intro x hx
  obtain ⟨w⟩ := S.property.2.2 ⟨v, S.property.1⟩ ⟨x, hx⟩
  exact stay w hv

private def completionMass (v : TorusVertex L L) (n : ℕ) (P R : Finset (TorusVertex L L)) : ℝ :=
  ∑ S : RootedTorusSupport v n, if P ⊆ S.val ∧ Disjoint S.val R then scaledShape S.val else 0

private theorem completionMass_split (v : TorusVertex L L) (n : ℕ)
    (P R : Finset (TorusVertex L L)) (y : TorusVertex L L) :
    completionMass v n P R =
      completionMass v n P (insert y R) + completionMass v n (insert y P) R := by
  unfold completionMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : y ∈ S.val <;>
    simp [Finset.disjoint_insert_right, Finset.insert_subset_iff, h]

private theorem completionMass_closed {v : TorusVertex L L} (n : ℕ)
    {P R : Finset (TorusVertex L L)} (hv : v ∈ P) (hf : front (torusGraph L L) P R = ∅)
    {M : ℝ} (hm : 0 ≤ M) (hp : scaledShape P ≤ M) : completionMass v n P R ≤ M := by
  classical
  unfold completionMass
  by_cases h : ∃ S : RootedTorusSupport v n, P ⊆ S.val ∧ Disjoint S.val R
  · obtain ⟨S, hs⟩ := h
    have he := closed_front_eq hv hf S hs.1 hs.2
    rw [Finset.sum_eq_single_of_mem S (Finset.mem_univ _), ite_eq_left hs, he]
    · exact hp
    intro T _ hne
    exact ite_eq_right fun ht ↦ hne (Subtype.ext ((closed_front_eq hv hf T ht.1 ht.2).trans he.symm))
  · rw [Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun hs ↦ h ⟨S, hs⟩]
    exact hm

/-- Both decisions remove one site from the undecided set. Thus the
potential bounds the total scaled weight, uniformly in the support size. -/
theorem FrontBound.sum_scaledShape_le (h : FrontBound L) (v : TorusVertex L L) (n : ℕ) :
    (∑ S : RootedTorusSupport v n, scaledShape S.val) ≤ 100 := by
  obtain ⟨H, hnonneg, hstart, hstop, hstep⟩ := h
  suffices hm : ∀ P R, v ∈ P → Disjoint P R → completionMass v n P R ≤ H P R by
    refine le_trans ?_ ((hm {v} ∅ (by simp) (by simp)).trans (hstart v))
    unfold completionMass
    refine Finset.sum_le_sum fun S _ ↦ ?_
    simp [S.property.1]
  intro P R hv hd
  induction he : (P ∪ R)ᶜ using Finset.strongInductionOn generalizing P R with
  | _ T ih =>
    subst T
    rcases (front (torusGraph L L) P R).eq_empty_or_nonempty with hf | ⟨y, hy⟩
    · exact completionMass_closed n hv hf (hnonneg P R) (hstop P R hd hf)
    obtain ⟨hp, hr, _⟩ := mem_front.mp hy
    have hlt : (insert y (P ∪ R))ᶜ ⊂ (P ∪ R)ᶜ :=
      Finset.compl_ssubset_compl.mpr (Finset.ssubset_insert (by simp [hp, hr]))
    rw [completionMass_split v n P R y]
    refine (add_le_add ?_ ?_).trans (hstep P R hd y hy)
    · exact ih _ hlt P (insert y R) hv (Finset.disjoint_insert_right.mpr ⟨hp, hd⟩)
        (by rw [Finset.union_insert])
    · exact ih _ hlt (insert y P) R (Finset.mem_insert_of_mem hv)
        (Finset.disjoint_insert_left.mpr ⟨hr, hd⟩) (by rw [Finset.insert_union])

/-- Undoing the normalization gives the required rate with no seam cost. -/
theorem sizeEstimate_of_front
    (h : ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)], 4 ≤ L → FrontBound L) :
    SizeEstimate := by
  refine ⟨100, 1, by norm_num, le_rfl, ?_⟩
  intro m _ _ _ hm v n
  have hs : (∑ S : RootedTorusSupport v n, weight S.val) / (0.99 : ℝ) ^ n ≤ 100 := by
    rw [Finset.sum_div]
    refine le_trans ?_ ((h m hm).sum_scaledShape_le v n)
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [scaledShape, S.property.2.1]
  have hp : 1 ≤ contourPrefactor n := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  rw [Real.one_rpow, mul_one, ← mul_assoc]
  exact ((div_le_iff₀ (by positivity)).mp hs).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp) (by positivity))

end PEPSProofs.BiasConstant
