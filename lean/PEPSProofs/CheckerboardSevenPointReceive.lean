import PEPSProofs.CheckerboardSevenPointPair

/-! One marked edge into the last singleton, including the original earlier labels. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T W : Finset V} {v : V}
  {b : CheckerboardSevenBlock}

omit [Fintype V] in
theorem deposit_distinct {M P : Type*} {D : ℕ} [NeZero D]
    (hd : Disjoint R S) (a : Seam G R S) {H : M → P → Rim G S → Fin D} (hh : Distinct H)
    (hz : ∀ m p, plug (R := R) (S := S) (fun _ ↦ 0) (H m p) = H m p) :
    Distinct (deposit a H) := by
  rintro ⟨m,i,p⟩ ⟨n,j,q⟩ he
  change deposit a H m (i,p) = deposit a H n (j,q) at he
  have hij := congrFun he ⟨a.val, (regionJoiningEdge_boundary _ _ hd a).2⟩
  simp only [deposit, ite_true] at hij
  have ht : (m,p) = (n,q) := by
    apply hh
    change H m p = H n q
    rw [← hz m p, ← hz n q]
    funext f
    by_cases hc : Cross R S f.val
    · simp only [plug,dite_eq_left hc]
    have hn : f.val ≠ a.val := fun h ↦ hc (h.symm ▸ a.property)
    simpa only [plug, deposit, dite_eq_right hc, ite_eq_right hc, ite_eq_right hn]
      using congrFun he f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  rw [hij]

attribute [local instance] looseIndices

theorem received_point (hr : Disjoint R T)
    (hs : Disjoint ({v} : Finset V) T) (hd : Disjoint R ({v} : Finset V))
    (a : Seam G R {v}) (h : V → Option (Fin 2)) :
    nextMoment (D := 7) (others a) (mark a (start {v} T)) vacuum (scaleAt 7 (powers G {v} T))
      (effectWeight 0 h) Finset.univ (8 / 3) =
      singleMoment (rowCount (h v) * 7 ^ supportDegree G T v) 1 := by
  have hp : 0 < rowCount (h v) * 7 ^ supportDegree G T v :=
    Nat.mul_pos (rows_pos _) (pow_pos (by decide) _)
  rw [deposited_moment, ← one_point hp]
  refine lintegral_congr fun y ↦ ?_
  rw [← net_moment, point_powers, point_degree]
  have hc : Fintype.card (Records G 7 {v} T) = 7 ^ supportDegree G T v := by
    rw [← point_degree]
    simp only [Records, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [point_moment (deposit_distinct hd a (start_distinct hs) (start_zero hr hs hd))
    hc h _ (Finset.mem_univ v)]
  apply moment_order (Equiv.prodUnique (Fin 7) Unit) (Equiv.prodUnique (Fin 2) Unit)
  intro i j
  change link y (i.1,j.1) * 1 = link y (i.1,j.1)
  exact mul_one _

theorem last_received (hW : W \ T = R ∪ {v}) (hd : Disjoint R ({v} : Finset V))
    (a : Seam G R {v}) (u : R) (e : IncidentEdge G u.val) (he : e.val = a.val)
    (h : V → Option (Fin 2)) (hw : h u.val = none) :
    charge G T W h Finset.univ ≤ charge G ({v} ∪ T) W h Finset.univ *
      singleMoment (rowCount (h v) * 7 ^ supportDegree G T v) 1 := by
  have ht : Disjoint (R ∪ {v}) T := hW ▸ Finset.sdiff_disjoint
  obtain ⟨hr,hs⟩ := Finset.disjoint_union_left.mp ht
  rw [← received_point hr hs hd a h]
  exact charge_white (u := u) hW hd h _ e he (Finset.mem_univ _) hw

theorem last_empty (hW : W \ T = {v}) (h : V → Option (Fin 2)) :
    charge G T W h Finset.univ = singleMoment (rowCount (h v) * 7 ^ supportDegree G T v) 0 := by
  have ht : Disjoint ({v} : Finset V) T := hW ▸ Finset.sdiff_disjoint
  rw [charge_initial, hW, point_initial ht h _ (Finset.mem_univ v), point_degree]
  exact zero_point (Nat.mul_pos (rows_pos _) (pow_pos (by decide) _))

end PEPSProofs.ReadoutBorn.SevenBoundary
