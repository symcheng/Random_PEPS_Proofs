import PEPSProofs.CheckerboardSevenRouteSend
import PEPSProofs.CheckerboardSevenBondResidual

/-! Induct along the paper's route on the actual nonseed vertices. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

open SevenGiftCertificate.TracedDimer

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {black : TorusVertex L L → Bool} {C U T : Finset (TorusVertex L L)}
  {p q : TorusVertex L L → ℕ} {b : CheckerboardSevenBlock} {k : ℕ} {A Z : ℝ≥0∞}

omit [NeZero L] [Fact (1 < L)] in
theorem route_site {x : TV} (ht : C ⊆ T) (hx : x ∉ T) :
    insert x T \ C = {x} ∪ (T \ C) := by
  have hn : x ∉ C := fun h ↦ hx (ht h)
  ext v
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  by_cases hv : v = x
  · simp [hv,hn]
  simp [hv]

omit [NeZero L] [Fact (1 < L)] in
theorem route_sites {x y : TV} (ht : C ⊆ T) (hx : x ∉ T) (hy : y ∉ T) (hn : x ≠ y) :
    insert x (insert y T) \ C = ({y} ∪ {x}) ∪ (T \ C) := by
  rw [route_site (ht.trans (Finset.subset_insert y T)) (by simp [hn,hx] : x ∉ insert y T),
    route_site ht hy, ← Finset.union_assoc, Finset.union_comm ({x} : Finset TV)]

theorem move_budget {h : TV → Option (Fin 2)} {r : ℝ≥0∞}
    (hw : ∀ y, black y = false → h y = none) (hc : MixedGifts)
    (ht : C ⊆ T) (hp : Pending black U p) (hm : Move black U p T q b k)
    (tail : Budget Γ C (T \ C) q h r) :
    Budget Γ C (U \ C) p h (pairRate b k * r) := by
  have hk := move_capacity hm hp
  have hs : Disjoint (T \ C) C := Finset.sdiff_disjoint
  have hu : T \ C ∪ C = T := Finset.sdiff_union_of_subset ht
  have hd (x : TV) (hx : x ∉ T) : Disjoint ({x} : Finset TV) C ∧
      Disjoint ({x} : Finset TV) (T \ C) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_sdiff]
    exact ⟨fun hh ↦ hx (ht hh),fun hh ↦ hx hh.1⟩
  cases hm with
  | @dark T p x i hx _ hi =>
    rw [route_site ht hx]
    intro J _ _ E he
    exact budget_drop (G := Γ) (p := p) (h := h) (b := .inl i) (hd x hx).1 hs (hd x hx).2 rfl
      (by rw [hu]; exact hi) hk (.inr rfl) tail E he
  | @light T p y w j hy hb hj _ hyw _ =>
    rw [route_site ht hy]
    intro J _ _ E he
    exact budget_light (p := p) (h := h) (j := j) (hd y hy).1 hs (hd y hy).2 (by rw [hu]; exact hj)
      ((hp y (Finset.mem_insert_self _ _)).2 hb) (hw y hb) hyw tail E he
  | @pair T p x y w i j hx hy hxy _ hb hi hj _ hyw _ =>
    rw [route_sites ht hx hy hxy.ne]
    intro J _ _ E he
    exact budget_dimer (p := p) (h := h) (i := i) (j := j) (Finset.disjoint_union_left.mpr ⟨(hd y hy).1,(hd x hx).1⟩)
      hs (Finset.disjoint_union_left.mpr ⟨(hd y hy).2,(hd x hx).2⟩) hxy.symm
      (by rw [hu]; exact hi) (by rw [hu]; exact hj) hk
      ((hp y (by simp)).2 hb) (hw y hb) hyw hc tail E he

theorem route_budget {h : TV → Option (Fin 2)}
    (hw : ∀ y, black y = false → h y = none) (hc : MixedGifts)
    (hr : Route black C U p A Z) : Budget Γ C (U \ C) p h (A * Z) := by
  induction hr with
  | start =>
    rw [Finset.sdiff_self, one_mul]
    intro J _ _ e he
    exact budget_empty Γ C _ h e he
  | extend hp hm hr ih =>
    rw [mul_mul_mul_comm]
    intro J _ _ e he
    exact move_budget hw hc (route_subset hr) hp hm ih e he

theorem shared_by_route {H : Finset TV} (hH : ∀ w ∈ H, black w = true)
    (hc : MixedGifts) (hr : Route black C U 0 A Z) (y : H → Fin 2) (B : Finset TV) :
    Shared H y B C U A Z := by
  have hw : ∀ v, black v = false → history H y v = none := by
    intro v hv
    have hn : v ∉ H := fun h ↦ Bool.false_ne_true (hv.symm.trans (hH v h))
    simp [history,hn]
  apply shared_active (route_subset hr)
  exact budget_begin (route_budget hw hc hr)

end PEPSProofs.ReadoutBorn.SevenBoundary
