import PEPSProofs.BiasConstantPlanarReduction
import PEPSProofs.BiasConstantSpinSum

/-! Apply the Wick tree estimate to every connected spanning bond set
on an induced square torus. The expansion of the activity and the
finite row test are separate inputs. -/

open SimpleGraph MeasureTheory PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {S : Type*} [Fintype S] [Nonempty S] (M : WickModel S)

theorem WickModel.spanning_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v, G.degree v ≤ 4)
    (hr : M.Rows) {F : Finset (Sym2 V)} (hF : F ∈ spanningSets G) :
    M.spinSum F ≤ M.rootCost * 1.056 ^ Fintype.card V := by
  obtain ⟨hs, hc⟩ := (mem_spanningSets G).mp hF
  let H := fromEdgeSet (F : Set (Sym2 V))
  have hle : H ≤ G := fun _ _ ha ↦ mem_edgeFinset.mp (hs ha.1)
  have he [i : Fintype H.edgeSet] : @edgeFinset V H i = F := by
    ext ⟨u,v⟩
    rw [mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (show G.Adj u v from mem_edgeFinset.mp (hs h)).ne⟩⟩
  have hb := M.spinSum_le H hr hc (fun v ↦ (degree_le_of_le hle).trans (hd v))
  rwa [@he H.fintypeEdgeSet] at hb

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private theorem support_degree_le (K : Finset (TorusVertex L L)) (v : K) :
    ((torusGraph L L).induce (K : Set (TorusVertex L L))).degree v ≤ 4 := by
  refine le_trans ?_ (torus_degree_four v.val).le
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective (fun u ↦ ⟨u.val.val, u.property⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

/-- The sum before tree elimination, with t bounded by 1/1152. -/
def WickModel.expansionBound (K : Finset (TorusVertex L L)) : ℝ :=
  (1 / 1152 : ℝ) ^ K.card *
    ∑ F ∈ spanningSets ((torusGraph L L).induce (K : Set (TorusVertex L L))), M.spinSum F

theorem WickModel.expansionBound_le (hr : M.Rows) (K : Finset (TorusVertex L L)) :
    M.expansionBound K ≤ wickBound M.rootCost K := by
  let H := (torusGraph L L).induce (K : Set (TorusVertex L L))
  have h (F) (hF : F ∈ spanningSets H) :
      M.spinSum F ≤ M.rootCost * 1.056 ^ K.card := by
    simpa only [show Fintype.card ↥(K : Set (TorusVertex L L)) = K.card from Fintype.card_coe K]
      using M.spanning_le H (support_degree_le K) hr hF
  unfold expansionBound wickBound
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, div_pow, div_pow, one_pow]
  ring

/-- The analytic input, before any tree bound. In the intended application
the model is the set of partial bijections meeting both replica pairs. -/
def WickModel.Expansion : Prop :=
  ∀ (m : ℕ) [NeZero m] [Fact (1 < m)] [Fact (2 < m)], 4 ≤ m →
    ∀ (μ : ℂ) (σ : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
      ∀ (B : Finset (TorusVertex m m)) (v w : TorusVertex m m), v ≠ w → v ∉ B → w ∉ B →
        let K := insert v (insert w B)
        let term := fun x ↦ |activity (meanBackground μ σ x) v w B| ^ 2
        ((torusGraph m m).induce (K : Set (TorusVertex m m))).Connected →
          Integrable term (nativeTorusLaw m 2 2) ∧
            (∫ x, term x ∂nativeTorusLaw m 2 2) ≤ M.expansionBound K

theorem WickModel.wickEstimate (he : M.Expansion) (hr : M.Rows) :
    WickEstimate M.rootCost := by
  intro m _ _ _ hm μ σ hσ hκ B v w hvw hv hw K term hconn
  obtain ⟨hi, hb⟩ := he m hm μ σ hσ hκ B v w hvw hv hw hconn
  exact ⟨hi, hb.trans (M.expansionBound_le hr K)⟩

/-- Conditional guarantee with separate expansion, row and planar inputs. -/
theorem fixed_bias_of_wick_model (he : M.Expansion) (hr : M.Rows)
    (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_planar_estimates M.rootCost_pos (M.wickEstimate he hr) ha ht

end PEPSProofs.BiasConstant
