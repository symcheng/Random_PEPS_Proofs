import PEPSProofs.CheckerboardSevenPointReceive
import PEPSProofs.CheckerboardSevenActivateSegment
import PEPSProofs.CheckerboardSevenSpliceScalar

/-! Close both original conditional cut estimates when the final point receives a single direction. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T W : Finset V} {v : V}
  {b : CheckerboardSevenBlock}

def activePair (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V)
    (h : V → Option (Fin 2)) :=
  charge G T W h Finset.univ * charge G T W (fun _ ↦ none) Finset.univ

theorem active_pair_split {M : Finset V} (ht : T ⊆ M) (hm : M ⊆ W)
    (h : V → Option (Fin 2)) :
    activePair G T W h ≤ activePair G M W h * activePair G T M h := by
  unfold activePair
  rw [mul_mul_mul_comm (charge G M W h _)]
  exact mul_le_mul' (charge_chain ht hm h _) (charge_chain ht hm _ _)

theorem active_pair_empty (hW : W \ T = {v}) (hb : b.internalEdge = 0)
    (hi : supportDegree G T v = b.firstEarlier)
    (h : V → Option (Fin 2)) (hq : h v = none ∨ b.blackCount = 1) :
    activePair G T W h ≤ pairRate b 0 := by
  rw [activePair, last_empty hW, last_empty hW, hi]
  exact mul_le_mul' (mixed_point_price hb (Nat.zero_le _) _ hq)
    (traced_point_price hb (Nat.zero_le _))

theorem active_pair_received (hW : W \ T = R ∪ {v}) (hd : Disjoint R ({v} : Finset V))
    (a : Seam G R {v}) (u : R) (e : IncidentEdge G u.val) (he : e.val = a.val)
    (hb : b.internalEdge = 0) (hi : supportDegree G T v = b.firstEarlier)
    (hk : 1 ≤ b.capacity) (h : V → Option (Fin 2)) (hw : h u.val = none)
    (hq : h v = none ∨ b.blackCount = 1) :
    activePair G T W h ≤ activePair G ({v} ∪ T) W h * pairRate b 1 := by
  refine (mul_le_mul' (last_received hW hd a u e he h hw)
    (last_received hW hd a u e he (fun _ ↦ none) rfl)).trans ?_
  rw [mul_mul_mul_comm, hi]
  exact mul_le_mul' le_rfl (mul_le_mul' (mixed_point_price hb hk _ hq) (traced_point_price hb hk))

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem shared_received {C A B H : Finset TV} {x : TV} {i : Fin 3}
    (ht : C ⊆ A) (hW : A \ C = B ∪ {x}) (hd : Disjoint B ({x} : Finset TV))
    (a : Seam Γ B {x}) (u : B) (e : IncidentEdge Γ u.val) (he : e.val = a.val)
    (hi : supportDegree Γ C x = i.val + 2) (hk : 1 ≤ (CheckerboardSevenBlock.capacity (.inl i)))
    (q : H → Fin 2) (hw : u.val ∉ H) (U : Finset TV)
    {m n : ℝ≥0∞} (hs : activePair Γ ({x} ∪ C) A (history H q) ≤ m * n) :
    Shared H q U C A (m * ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl i) 1 : ℝ))
      (n * ENNReal.ofReal (tracedTarget (.inl i) 1 : ℝ)) := by
  apply shared_active ht
  rw [mul_mul_mul_comm m]
  exact (active_pair_received (b := .inl i) hW hd a u e he rfl hi hk (history H q)
    (by simp [history,hw]) (.inr rfl)).trans (mul_le_mul' hs le_rfl)

omit [Fintype V] in
theorem transmit_edge {x y : V} (hx : x ∉ R) (hy : y ∈ R) (hadj : G.Adj y x) :
    ∃ a : Seam G R {x}, ∃ e : IncidentEdge G y, e.val = a.val := by
  have ha : Cross R {x} (ManyBody.Edge.ofAdj hadj) := by
    rcases ManyBody.Edge.ofAdj_endpoints hadj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp [Cross,h₁,h₂,hx,hy,hadj.ne]
  refine ⟨⟨_,ha⟩,⟨ManyBody.Edge.ofAdj hadj,?_⟩,rfl⟩
  exact (ManyBody.Edge.ofAdj_endpoints hadj).imp And.left And.right

/-- A complete two-site transfer from the actual sharp history and adjacency.
The black site may be unmeasured and either site can lie outside U. -/
theorem shared_light_dark {C A H : Finset TV} {x y : TV} {i j : Fin 3}
    (ht : C ⊆ A) (hW : A \ C = {y} ∪ {x}) (hadj : (Γ).Adj y x)
    (hi : supportDegree Γ C x = i.val + 2) (hk : 1 ≤ CheckerboardSevenBlock.capacity (.inl i))
    (hj : supportDegree Γ ({x} ∪ C) y = j.val + 2)
    (q : H → Fin 2) (hw : y ∉ H) (U : Finset TV) :
    Shared H q U C A
      (ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inl j)) 0 : ℝ) *
        ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl i) 1 : ℝ))
      (ENNReal.ofReal (tracedTarget (.inr (.inl j)) 0 : ℝ) *
        ENNReal.ofReal (tracedTarget (.inl i) 1 : ℝ)) := by
  have hd : Disjoint ({y} : Finset TV) {x} := by simp [hadj.ne]
  obtain ⟨a,e,he⟩ := transmit_edge (R := {y}) (by simp [hadj.ne.symm]) (Finset.mem_singleton_self y) hadj
  refine shared_received ht hW hd a ⟨y,Finset.mem_singleton_self _⟩ e he hi hk q hw U ?_
  have h' : A \ ({x} ∪ C) = {y} := by
    have hs : A \ ({x} ∪ C) = (A \ C) \ {x} := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hs, hW]
    ext w
    simp [hadj.ne]
  exact active_pair_empty (b := .inr (.inl j)) h' rfl hj (history H q)
    (.inl (by simp [history,hw]))

end PEPSProofs.ReadoutBorn.SevenBoundary
