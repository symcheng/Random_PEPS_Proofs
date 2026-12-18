import PEPSProofs.CheckerboardSevenRoutePoint

/-! Two distinct white sites transmit independent directions to one terminal black site. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {x y u : V}

theorem widen_seam (hd : Disjoint R (S ∪ T)) (a : Seam G R T) :
    ∃ c : Seam G R (S ∪ T), c.val = a.val := by
  refine ⟨⟨a.val,(bonds_seam hd).mp ?_⟩,rfl⟩
  rw [bonds_rev, bonds_union, bonds_rev G T R]
  exact Finset.mem_union_right _ ((bonds_seam (Finset.disjoint_union_right.mp hd).2).mpr a.property)

theorem two_tail {i j : Fin 3}
    (hu : Disjoint ({u} : Finset V) T) (hy : Disjoint ({y} : Finset V) T)
    (hx : Disjoint ({x} : Finset V) T) (hd : Disjoint ({u} : Finset V) ({y} ∪ {x}))
    (hd' : Disjoint ({y} : Finset V) {x})
    (a : Seam G {u} {x}) (b : Seam G {y} {x})
    (hi : supportDegree G T x = i.val + 2) (hk : 2 ≤ CheckerboardSevenBlock.capacity (.inl i))
    (hj : supportDegree G ({x} ∪ T) y = j.val + 2)
    (c : Seam G {u} ({y} ∪ {x})) (hc : c.val = a.val)
    (h : V → Option (Fin 2)) (hw : h y = none) :
    stockedPair T (addArrival (T := T) hd c (noInputs G ({y} ∪ {x})) (fun i ↦ i.elim)) h ≤
      pairRate (.inr (.inl j)) 0 * pairRate (.inl i) 2 := by
  have huv := Finset.disjoint_union_right.mp hd
  let f := addArrival (T := {y} ∪ T) huv.2 a (noInputs G {x}) (fun i ↦ i.elim)
  have hf : ∀ t, (f t).val ∉ bonds G {x} ({y} ∪ T) :=
    arrival_exterior (Finset.disjoint_union_right.mpr ⟨huv.1,hu⟩)
      (Finset.disjoint_union_right.mpr ⟨hd'.symm,hx⟩) huv.2 a _ _
  refine (white_send hy hx hd' ?_ hf hj b h hw).trans (mul_le_mul' le_rfl ?_)
  · rintro (_ | t)
    · exact hc
    exact t.elim
  have hk' : Fintype.card (Unit ⊕ (Unit ⊕ Empty)) ≤ CheckerboardSevenBlock.capacity (.inl i) := by
    simpa using hk
  simpa using stocked_last (b := .inl i) hx (arrival_exterior hy hx hd' b f hf) rfl hi hk' h (.inr rfl)

theorem active_two_donors {W : Finset V} {i j k : Fin 3}
    (hW : W \ T = {u} ∪ ({y} ∪ {x})) (hne : u ≠ y) (ha : G.Adj u x) (hb : G.Adj y x)
    (hi : supportDegree G T x = i.val + 2) (hk : 2 ≤ CheckerboardSevenBlock.capacity (.inl i))
    (hj : supportDegree G ({x} ∪ T) y = j.val + 2)
    (hu : supportDegree G (({y} ∪ {x}) ∪ T) u = k.val + 2)
    (h : V → Option (Fin 2)) (hw : h y = none) (hw' : h u = none) :
    activePair G T W h ≤ pairRate (.inr (.inl k)) 0 *
      (pairRate (.inr (.inl j)) 0 * pairRate (.inl i) 2) := by
  have ht : Disjoint ({u} ∪ ({y} ∪ {x})) T := hW ▸ Finset.sdiff_disjoint
  obtain ⟨hut,hst⟩ := Finset.disjoint_union_left.mp ht
  obtain ⟨hyt,hxt⟩ := Finset.disjoint_union_left.mp hst
  have hd : Disjoint ({u} : Finset V) ({y} ∪ {x}) := by simp [hne,ha.ne]
  have hd' : Disjoint ({y} : Finset V) {x} := by simp [hb.ne]
  obtain ⟨a,_⟩ := transmit_edge (R := {u}) (by simp [ha.ne.symm]) (Finset.mem_singleton_self u) ha
  obtain ⟨b,_⟩ := transmit_edge (R := {y}) (by simp [hb.ne.symm]) (Finset.mem_singleton_self y) hb
  obtain ⟨c,hc⟩ := widen_seam hd a
  rw [activePair, stocked_empty hW, stocked_empty hW]
  exact (white_send (D := noInputs G _) (f := noInputs G _) hut hst hd
    (fun t ↦ t.elim) (fun t ↦ t.elim) hu c h hw').trans
      (mul_le_mul' le_rfl (two_tail hut hyt hxt hd hd' a b hi hk hj c hc h hw))

open SevenGiftCertificate.TracedDimer
variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem shared_two_donors {C A H : Finset TV} {x y u : TV} {i j k : Fin 3}
    (ht : C ⊆ A) (hW : A \ C = {u} ∪ ({y} ∪ {x})) (hne : u ≠ y)
    (ha : (Γ).Adj u x) (hb : (Γ).Adj y x)
    (hi : supportDegree Γ C x = i.val + 2) (hk : 2 ≤ CheckerboardSevenBlock.capacity (.inl i))
    (hj : supportDegree Γ ({x} ∪ C) y = j.val + 2)
    (hu : supportDegree Γ (({y} ∪ {x}) ∪ C) u = k.val + 2)
    (q : H → Fin 2) (hw : y ∉ H) (hw' : u ∉ H) (U : Finset TV) :
    Shared H q U C A
      (ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inl k)) 0 : ℝ) *
        (ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inl j)) 0 : ℝ) *
         ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl i) 2 : ℝ)))
      (ENNReal.ofReal (tracedTarget (.inr (.inl k)) 0 : ℝ) *
        (ENNReal.ofReal (tracedTarget (.inr (.inl j)) 0 : ℝ) *
         ENNReal.ofReal (tracedTarget (.inl i) 2 : ℝ))) := by
  apply shared_active ht
  rw [mul_mul_mul_comm, mul_mul_mul_comm
    (ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inl j)) 0 : ℝ))]
  exact active_two_donors hW hne ha hb hi hk hj hu (history H q)
    (by simp [history,hw]) (by simp [history,hw'])

end PEPSProofs.ReadoutBorn.SevenBoundary
