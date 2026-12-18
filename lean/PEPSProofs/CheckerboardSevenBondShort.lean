import PEPSProofs.CheckerboardSevenBondCover

/-! Identify the only possible positive transfer with at most two vertices. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}
variable {H B C R U W : Finset (TorusVertex L L)} {black : TorusVertex L L → Bool}
  {p q : TorusVertex L L → ℕ} {A Z a z : ℝ≥0∞} {k : ℕ} {b : CheckerboardSevenBlock}

theorem move_size (hm : Move black U p T q b k) :
    U.card = T.card + 1 + b.internalEdge := by
  cases hm with
  | dark hx _ _ => rw [Finset.card_insert_of_notMem hx]; rfl
  | light hv _ _ _ _ _ => rw [Finset.card_insert_of_notMem hv]; rfl
  | pair hx hv ha _ _ _ _ _ _ _ =>
    rw [Finset.card_insert_of_notMem (by simp [ha.ne, hx]), Finset.card_insert_of_notMem hv]
    rfl

theorem empty_of_size (ho : Outstanding black C R W U p a z) (h : W.card ≤ U.card) :
    settled C U p ∧ a = 1 ∧ z = 1 := by
  cases ho with
  | empty hs => exact ⟨hs, rfl, rfl⟩
  | step h₁ _ hm _ =>
    have := Finset.card_le_card (outstanding_subset h₁)
    have := move_size hm
    omega

theorem paid_recipient (hm : Move black U p T q b k) (hk : 0 < k) (hC : C ⊆ T) :
    ¬ settled C U p := by
  intro hs
  cases hm with
  | dark hx _ _ | pair hx _ _ _ _ _ _ _ _ _ =>
    exact (Nat.ne_of_gt hk) (hs _ (Finset.mem_insert_self _ _) (fun h ↦ hx (hC h)))
  | light => exact (lt_irrefl _ hk)

theorem single_sender (ho : Outstanding black C R W U p a z)
    (hsize : W.card ≤ U.card + 1) (hx : x ∈ U) (hn : x ∉ C) (hk : 0 < p x) :
    ∃ (v : TV) (j : Fin 3), W = insert v U ∧ v ∉ U ∧ (Γ).Adj v x ∧ black v = false ∧
      supportDegree Γ U v = j.val + 2 ∧ a = singleCost false j ∧ z = singleCost false j := by
  cases ho with
  | empty hs => exact (Nat.ne_of_gt hk (hs x hx hn)).elim
  | step h₁ _ hm _ =>
    have hc := Finset.card_le_card (outstanding_subset h₁)
    have he := move_size hm
    obtain ⟨hs, rfl, rfl⟩ := empty_of_size h₁ (by omega)
    have hp := hs x (move_subset hm hx) hn
    cases hm with
    | dark => omega
    | @light T r v w j hv hl hj hw ha _ =>
      have hwx : w = x := by
        by_contra h
        simp [sendTo, h, hp] at hk
      subst w
      rw [one_mul, one_mul]
      have hW := (Finset.eq_of_subset_of_card_le (outstanding_subset h₁) (by omega)).symm
      exact ⟨v, j, hW, hv, ha, hl, hj, rfl, rfl⟩
    | pair =>
      simp only [CheckerboardSevenBlock.internalEdge] at he
      omega

theorem short_cover (hH : ∀ w ∈ H, black w = true)
    (ho : Outstanding black C R W U p a z) (hp : Pending black U p)
    (hm : Move black U p T q b k) (hk : 0 < k) (hC : C ⊆ T)
    (hsize : W.card ≤ T.card + 2) :
    Cover H B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  have hw : U.card < W.card := by
    by_contra! h
    exact paid_recipient hm hk hC (empty_of_size ho h).1
  have he := move_size hm
  have hc := move_capacity hm hp
  cases hm with
  | @dark T p x i hx _ hi =>
    obtain ⟨v, j, rfl, hv, ha, hl, hj, rfl, rfl⟩ :=
      single_sender ho (by omega) (Finset.mem_insert_self _ _) (fun h ↦ hx (hC h)) hk
    have hvH : v ∉ H := fun h ↦ Bool.false_ne_true (hl.symm.trans (hH v h))
    change p x ≤ 1 * (4 - (i.val + 2) - 0) at hc
    exact Cover.receive hx hv ha hvH hi hj hk (by omega)
  | light => omega
  | pair =>
    simp only [CheckerboardSevenBlock.internalEdge] at he
    omega

end PEPSProofs.ReadoutBorn.CheckerboardSeven
