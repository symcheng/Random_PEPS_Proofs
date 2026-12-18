import PEPSProofs.AmplitudeFinitePowersConditionalPatch

/-! Cut cost of a union under two exterior conditions on the same fresh Gaussian sample. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}

def freeCut (G : SimpleGraph V) [DecidableRel G.Adj] (O S : Finset V) :=
  Finset.univ.filter fun e : Edge G ↦ ¬edgeTouches O e ∧ ¬(e.val.1 ∈ S ↔ e.val.2 ∈ S)

theorem freeCut_card (G : SimpleGraph V) [DecidableRel G.Adj] (O S : Finset V) :
    (freeCut G O S).card = (pinCut G O S).card := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.val) ?_ ?_ ?_
  · exact fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  intro e he
  have h := (Finset.mem_filter.mp he).2
  exact ⟨⟨e, fun h' ↦ h.1 (Or.inl h'.1)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

variable {P B : Finset V}

theorem pinCut_union (G : SimpleGraph V) [DecidableRel G.Adj] (hp : P ⊆ O) (A B : Finset V) :
    (freeCut G O (A ∪ B)).card ≤ (pinCut G O A).card + (pinCut G P B).card := by
  rw [← freeCut_card, ← freeCut_card]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro e he
  obtain ⟨ho, h⟩ := (Finset.mem_filter.mp he).2
  have hn : ¬edgeTouches P e := fun he' ↦ ho (he'.imp (@hp _) (@hp _))
  by_cases ha : e.val.1 ∈ A ↔ e.val.2 ∈ A
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, fun hb ↦ h ?_⟩
    simp only [Finset.mem_union, ha, hb]
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, ha⟩)

theorem abs_pair_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ |f x * g x|) μ ∧
      (∫ x, |f x * g x| ∂μ) ≤ Real.sqrt ((∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ) := by
  have h₂ (u : Ω → ℝ) (hu : Integrable (fun x ↦ u x ^ 2) μ) :
      MemLp (fun x ↦ |u x|) 2 μ := by
    have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable
    simp only [Real.sqrt_sq_eq_abs] at hm
    exact (memLp_two_iff_integrable_sq hm).mpr (by simpa only [sq_abs] using hu)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x ↦ |f x|) (g := fun x ↦ |g x|) (ae_of_all _ fun _ ↦ abs_nonneg _)
    (ae_of_all _ fun _ ↦ abs_nonneg _) (by simpa using h₂ _ hf) (by simpa using h₂ _ hg)
  simp_rw [abs_mul]
  refine ⟨(h₂ _ hf).integrable_mul (h₂ _ hg), ?_⟩
  rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] using h

theorem patch_pair [NeZero D] (X Y : SiteRows G D 1) (hp : P ⊆ O)
    (ha : Disjoint O A) (hb : Disjoint P B) {k : ℕ}
    (hc : 2 * k ≤ (freeCut G O (A ∪ B)).card) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x ↦ |fixedCoeff X O A x * fixedCoeff Y P B x|
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤
      (D : ℝ)⁻¹ ^ k * (partialContraction X O * partialContraction Y P) := by
  intro μ f
  obtain ⟨hi, hi'⟩ := fixedCoeff_second X ha
  obtain ⟨hj, hj'⟩ := fixedCoeff_second Y hb
  obtain ⟨hu, hu'⟩ := abs_pair_bound hi hj
  refine ⟨hu, hu'.trans ?_⟩
  have hX := partialContraction_nonneg X O
  have hY := partialContraction_nonneg Y P
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (mul_le_mul hi' hj' (integral_nonneg fun _ ↦ sq_nonneg _)
    (by positivity)).trans ?_⟩
  rw [mul_mul_mul_comm, ← pow_add, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm k]
  have hq : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos D)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hq
    (hc.trans (pinCut_union G hp A B))) (by positivity)

end PEPSProofs.AmplitudeFinitePowers
