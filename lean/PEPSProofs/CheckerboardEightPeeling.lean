import PEPSProofs.CheckerboardEightEdge

/-! Attach the fixed checkerboard color to each spin. The peeling graph may omit
interior bonds, but the local weights always use the full support degree. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

variable {V : Type*} [LinearOrder V] {G J : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel J.Adj]

def choices (c : Fin 2) : Finset Colored := wickSpinStates.image (Prod.mk c)

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (color : V → Fin 2)
    (v : V) (a : Colored) : ℝ := site (color v) (supportDegree G S v) a.2

theorem choices_iff (a : Colored) (c : Fin 2) :
    a ∈ choices c ↔ a.1 = c ∧ a.2 ∈ wickSpinStates := by
  rcases a with ⟨b, t⟩
  simp [choices, eq_comm, and_comm]

theorem tagged_row (ht : Checked) {D : ℝ} (hD : 8 ≤ D)
    (color : V → Fin 2) (hc : ∀ x y, G.Adj x y → color y = 1 - color x)
    {S T : Finset V} (hT : T ⊆ S) (hJ : J ≤ G) (v : V) (hd : supportDegree G S v ≤ 4)
    (σ : V → Colored) (hσ : ∀ x ∈ T, σ x ∈ choices (color x))
    (h₁ : 0 < supportDegree J T v) (h₂ : supportDegree J T v ≤ 2) :
    (∑ t ∈ choices (color v), weight G S color v t *
      ∏ x ∈ T.filter (J.Adj v), edge D (σ x) t) ≤
      tariff (color v) (supportDegree G S v) (supportDegree J T v) := by
  have hdeg : supportDegree J T v ≤ supportDegree G S v := by
    apply Finset.card_le_card
    exact fun x hx ↦ Finset.mem_filter.mpr
      ⟨hT (Finset.mem_filter.mp hx).1, hJ (Finset.mem_filter.mp hx).2⟩
  have hm (x : V) (hx : x ∈ T.filter (J.Adj v)) :=
    (choices_iff _ _).mp (hσ x (Finset.mem_filter.mp hx).1)
  rw [choices, Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  refine le_trans (le_of_eq ?_) (predecessor ht hD (color v) hd (T.filter (J.Adj v))
    (fun x ↦ (σ x).2) (fun x hx ↦ (hm x hx).2) h₁ h₂ hdeg)
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (_ * ·) (Finset.prod_congr rfl fun x hx ↦ ?_)
  have e : σ x = (1 - color v, (σ x).2) := Prod.ext
    ((hm x hx).1.trans (hc _ _ (hJ (Finset.mem_filter.mp hx).2))) rfl
  exact congrArg (fun z ↦ edge D z (color v, τ)) e

theorem initial (d : ℕ) : (∑ a ∈ choices 0, site 0 d a.2) ≤ 21 * base 0 d := by
  rw [choices, Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  refine (Finset.sum_le_sum fun t _ ↦ root d t).trans_eq ?_
  rw [Finset.sum_const, wickSpinStates_card, nsmul_eq_mul]
  norm_num

theorem peel (ht : Checked) {D : ℝ} (hD : 8 ≤ D) (hJ : J ≤ G)
    (color : V → Fin 2) (hc : ∀ x y, G.Adj x y → color y = 1 - color x)
    {S T : Finset V} (hd : ∀ v, supportDegree G S v ≤ 4)
    {r : V} (hr : color r = 0) {k : ℕ} (hp : RootedPeeling J r T k) (hs : T ⊆ S) :
    supportSpinSum J (fun v ↦ choices (color v)) (edge D) (weight G S color) T ≤
      21 * (∏ v ∈ T, base (color v) (supportDegree G S v)) * extra ^ k := by
  have ins (T : Finset V) {v : V} (hv : v ∉ T) := supportSpinSum_insert J
    (fun x ↦ choices (color x)) (edge D) (edge_comm D) (weight G S color) T hv
  induction hp with
  | root =>
    rw [show ({r} : Finset V) = insert r ∅ by simp, ins ∅ (by simp)]
    simpa [supportEdgeProduct, weight, hr] using initial (supportDegree G S r)
  | @append T k v _ hv h₁ h₂ ih =>
    have hT := Finset.Subset.trans (Finset.subset_insert v T) hs
    have hx : 0 ≤ tariff (color v) (supportDegree G S v) (supportDegree J T v) := by
      unfold tariff base extra
      positivity
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (ih hT) hx).trans_eq ?_)
    · rw [ins T hv, supportSpinSum, Finset.sum_mul]
      refine Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left
        (tagged_row ht hD color hc hT hJ v (hd v) (spinAt T σ) ?_ h₁ h₂) ?_
      · intro x hx
        rw [spinAt, dite_eq_left hx]
        exact Finset.mem_pi.mp hσ x hx
      exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ site_nonneg _ _ _)
        (supportEdgeProduct_nonneg J _ T fun _ _ _ _ ↦ edge_nonneg (by linarith) _ _)
    rw [Finset.prod_insert hv, pow_add, tariff]
    ac_rfl

end PEPSProofs.ReadoutBorn.CheckerboardEight
