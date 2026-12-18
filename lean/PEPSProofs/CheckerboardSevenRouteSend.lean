import PEPSProofs.CheckerboardSevenRouteSplit

/-! The joining edge increments exactly the intended recipient's count. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T : Finset V} {I : Type} [Fintype I]
  {p : V → ℕ} {y w : V}

theorem crossed_recipient (hd : Disjoint R S) (hy : y ∈ R) (hw : w ∈ S) (ha : G.Adj y w) :
    ∃ a : Seam G R S, ∃ b : IncidentEdge G y, b.val = a.val ∧
      ∀ v ∈ S, hits a.val v = if w = v then 1 else 0 := by
  have hm : ManyBody.Edge.ofAdj ha ∈ bonds G R S := by
    rw [mem_bonds]
    rcases ManyBody.Edge.ofAdj_endpoints ha with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,hy,hw]
  refine ⟨⟨_,(bonds_seam hd).mp hm⟩,⟨ManyBody.Edge.ofAdj ha,?_⟩,rfl,?_⟩
  · exact (ManyBody.Edge.ofAdj_endpoints ha).imp And.left And.right
  intro v hv
  have hn : y ≠ v := fun he ↦ Finset.disjoint_left.mp hd hy (he.symm ▸ hv)
  rcases ManyBody.Edge.ofAdj_endpoints ha with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    simp [hits,h₁,h₂,hn]

theorem accounts_send (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    {f : I ↪ Rim G S} (hf : Accounts (R ∪ T) f p) {a : Seam G R S}
    (ha : ∀ v ∈ S, hits a.val v = if w = v then 1 else 0) :
    Accounts T (addArrival hd a f hf.1) (fun v ↦ p v + if w = v then 1 else 0) := by
  refine ⟨arrival_exterior hr hs hd a f hf.1,fun v hv ↦ ?_⟩
  dsimp only
  rw [← hf.2 v hv, ← ha v hv, add_comm, incomingCount, Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

variable {h : V → Option (Fin 2)} {r : ℝ≥0∞} {b : CheckerboardSevenBlock}

theorem budget_away (hw : w ∉ S)
    (hb : Budget G T S (fun v ↦ p v + if w = v then 1 else 0) h r) :
    Budget G T S p h r := by
  intro J _ _ f hf
  refine hb f ⟨hf.1,fun v hv ↦ ?_⟩
  have hn : w ≠ v := fun he ↦ hw (he.symm ▸ hv)
  simp only [hf.2 v hv,ite_eq_right hn,add_zero]

theorem budget_drop (hr : Disjoint ({y} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({y} : Finset V) S)
    (hb : b.internalEdge = 0) (hi : supportDegree G (S ∪ T) y = b.firstEarlier)
    (hk : p y ≤ b.capacity) (hq : h y = none ∨ b.blackCount = 1)
    (tail : Budget G T S p h r) :
    Budget G T ({y} ∪ S) p h (pairRate b (p y) * r) := by
  classical
  intro N _ _ E he
  obtain ⟨P,e,f,c,ha⟩ := aligned_exists E
  obtain ⟨hl,hf⟩ := aligned_accounts hd ha he
  have hm := singleton_count hl
  rw [← hm] at hk ⊢
  exact (aligned_drop hr hs hd ha hl.1 hf.1 hb hi hk h hq).trans
    (mul_le_mul' le_rfl (tail f (accounts_drop hf)))

theorem budget_light (hr : Disjoint ({y} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({y} : Finset V) S)
    {j : Fin 3} (hi : supportDegree G (S ∪ T) y = j.val + 2) (hz : p y = 0)
    (hq : h y = none) (ha : G.Adj y w)
    (tail : Budget G T S (fun v ↦ p v + if w = v then 1 else 0) h r) :
    Budget G T ({y} ∪ S) p h (pairRate (.inr (.inl j)) 0 * r) := by
  classical
  by_cases hw : w ∈ S
  · intro E he
    obtain ⟨P,e,f,c,hal⟩ := aligned_exists E
    obtain ⟨hl,hf⟩ := aligned_accounts hd hal he
    obtain ⟨a,_,_,hu⟩ := crossed_recipient hd (Finset.mem_singleton_self y) hw ha
    have hm := (singleton_count hl).trans hz
    rw [← hm]
    exact (aligned_send (b := .inr (.inl j)) hr hs hd hal hl.1 hf.1 rfl hi
      (by rw [hm]; exact Nat.zero_le _) a h hq).trans
        (mul_le_mul' le_rfl (tail _ (accounts_send hr hs hd hf hu)))
  rw [← hz]
  exact budget_drop (b := .inr (.inl j)) hr hs hd rfl hi (by rw [hz]; exact Nat.zero_le _) (.inl hq) (budget_away hw tail)

open SevenDimerCertificate (dimerBlock)
open SevenGiftCertificate.TracedDimer

theorem budget_dimer {x : V} {i j : Fin 3}
    (hr : Disjoint ({y} ∪ {x} : Finset V) T)
    (hs : Disjoint S T) (hd : Disjoint ({y} ∪ {x} : Finset V) S)
    (hadj : G.Adj y x) (hi : supportDegree G (S ∪ T) x = i.val + 1)
    (hj : supportDegree G (S ∪ T) y = j.val + 1)
    (hk : p x ≤ (dimerBlock i j).capacity) (hz : p y = 0)
    (hq : h y = none) (ha : G.Adj y w) (hc : MixedGifts)
    (tail : Budget G T S (fun v ↦ p v + if w = v then 1 else 0) h r) :
    Budget G T (({y} ∪ {x}) ∪ S) p h (pairRate (dimerBlock i j) (p x) * r) := by
  classical
  intro N _ _ E he
  obtain ⟨P,d,f,c,hal⟩ := aligned_exists E
  obtain ⟨hl,hf⟩ := aligned_accounts hd hal he
  obtain ⟨e,hai,hei⟩ := dimer_restrict (by simp [hadj.ne]) hl hz
  have hm := singleton_count hei
  rw [← hm] at hk ⊢
  obtain ⟨hy,hx⟩ := Finset.disjoint_union_left.mp hr
  obtain ⟨hy',hx'⟩ := Finset.disjoint_union_left.mp hd
  have hp : PairProfile T S y e i j := ⟨hy,hx,hs,hy',hx',hadj,hei.1,hi,hj,hk⟩
  by_cases hw : w ∈ S
  · obtain ⟨a,u,hu,hv⟩ := crossed_recipient hd (by simp : y ∈ ({y} ∪ {x} : Finset V)) hw ha
    exact (aligned_dimer_send hp hai hal hf.1 h hq hc a u hu).trans
      (mul_le_mul' le_rfl (tail _ (accounts_send hr hs hd hf hv)))
  exact (aligned_dimer_drop hp hai hal hf.1 h hq hc).trans
    (mul_le_mul' le_rfl (budget_away hw tail f (accounts_drop hf)))

end PEPSProofs.ReadoutBorn.SevenBoundary
