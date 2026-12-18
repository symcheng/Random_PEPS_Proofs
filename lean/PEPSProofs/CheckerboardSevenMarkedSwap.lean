import PEPSProofs.CheckerboardSevenMarked
import PEPSProofs.ReadoutReplica

/-! Paired bond labels with zero denoting the identity (main.tex 9225–9246,
9327–9332). Only edges internal to the selected support are exchanged. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {K : ℕ} [NeZero K]
variable {H : Finset V → Finset V} {r : V} {A B S : Finset V}
variable {l : ReplicaLabels G K}

/-- K counts basis operators on a bond, so in dimension D it is D². -/
def marked (l : ReplicaLabels G K) (x y : V) : Prop :=
  ∃ h : G.Adj x y, l (Edge.ofAdj h) ≠ (0, 0)

/-- The identity background at inactive vertices. -/
def Compatible (A : Finset V) (l : ReplicaLabels G K) : Prop :=
  ∀ e, l e ≠ (0, 0) → edgeInside A e

theorem marked_active (hl : Compatible A l) (x y : V) (hm : marked l x y) : y ∈ A := by
  obtain ⟨h, he⟩ := hm
  obtain ⟨hu, hv⟩ := hl (Edge.ofAdj h) he
  rcases Edge.ofAdj_endpoints h with ⟨_, hy⟩ | ⟨hy, _⟩
  · exact hy ▸ hv
  · exact hy ▸ hu

def exchange (S : Finset V) (l : ReplicaLabels G K) : ReplicaLabels G K :=
  fun e ↦ if edgeInside S e then (l e).swap else l e

omit [NeZero K] in
theorem exchange_twice (S : Finset V) (l : ReplicaLabels G K) :
    exchange S (exchange S l) = l := by
  funext e
  simp only [exchange]
  split <;> rfl

theorem exchange_zero (S : Finset V) (l : ReplicaLabels G K) (e : Edge G) :
    exchange S l e = (0, 0) ↔ l e = (0, 0) := by
  unfold exchange
  split
  · simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, and_comm]
  · rfl

theorem exchange_compatible (S : Finset V) (hl : Compatible A l) :
    Compatible A (exchange S l) := by
  exact fun e he ↦ hl e (mt (exchange_zero S l e).mpr he)

theorem exchange_marked (S : Finset V) (l : ReplicaLabels G K) :
    marked (exchange S l) = marked l := by
  funext x y
  exact propext (exists_congr fun h : G.Adj x y ↦ not_congr (exchange_zero S l (Edge.ofAdj h)))

theorem marked_inside (hs : Stable H (marked l) r A S) (hl : Compatible A l)
    (e : Edge G) (ht : edgeTouches S e) (he : l e ≠ (0, 0)) : edgeInside S e := by
  obtain ⟨ha, hb⟩ := hl e he
  rcases ht with hu | hv
  · refine ⟨hu, hs.2 _ hb (Or.inr ⟨_, hu, e.2.2, ?_⟩)⟩
    rwa [Edge.ofAdj_eq_of_endpoints e.2.2 e (Or.inl ⟨rfl, rfl⟩)]
  · refine ⟨hs.2 _ ha (Or.inr ⟨_, hv, e.2.2.symm, ?_⟩), hv⟩
    rwa [Edge.ofAdj_eq_of_endpoints e.2.2.symm e (Or.inr ⟨rfl, rfl⟩)]

variable [DecidableRel G.Adj]

theorem exchange_at_mem (hs : Stable H (marked l) r A S) (hl : Compatible A l)
    {v : V} (hv : v ∈ S) :
    replicaAtSite v (exchange S l) = (replicaAtSite v l).swap := by
  have h (e : IncidentEdge G v) : exchange S l e.val = (l e.val).swap := by
    have ht : edgeTouches S e.val := (incidentToTouch (G := G) ⟨v, hv⟩ e).property
    unfold exchange
    split
    · rfl
    · rename_i he
      have hz : l e.val = (0, 0) := by
        by_contra hn
        exact he (marked_inside hs hl _ ht hn)
      rw [hz]
      rfl
  apply Prod.ext <;> funext e <;> simp only [replicaAtSite, atSite, h, Prod.swap]

omit [NeZero K] in
theorem exchange_outside (l : ReplicaLabels G K) {v : V} (hv : v ∉ S) :
    replicaAtSite v (exchange S l) = replicaAtSite v l := by
  have h (e : IncidentEdge G v) : exchange S l e.val = l e.val := by
    refine ite_eq_right fun he ↦ hv ?_
    rcases e.property with ha | hb
    · exact ha ▸ he.1
    · exact hb ▸ he.2
  apply Prod.ext <;> funext e <;> simp only [replicaAtSite, atSite, h]

abbrev Coefficients (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :=
  (v : V) → SiteIndex G K v → ℂ

/-- Identity in a trace-orthonormal basis whose first element is the identity. -/
def unitCoeff (v : V) (i : SiteIndex G K v) : ℂ := by
  classical
  exact if i = 0 then 1 else 0

/-- The two-copy determinant expanded at each site in bond coefficients.
At the root k and f are antisymmetrized. At an ordinary active site subtract
the product of the two inactive coefficients. Outside B only one copy is used. -/
def factor (f k : Coefficients G K) (B A : Finset V) (r v : V) (i : ReplicaIndex G K v) : ℂ :=
  let idle := unitCoeff v i.1 * unitCoeff v i.2
  if v = r then k v i.1 * f v i.2 - f v i.1 * k v i.2
  else if v ∈ A then f v i.1 * (if v ∈ B then f v i.2 else unitCoeff v i.2) - idle
  else idle

variable (f k : Coefficients G K)

theorem root_factor (B A : Finset V) (r : V) (i : ReplicaIndex G K r) :
    factor f k B A r r i.swap = -factor f k B A r r i := by
  simp only [factor, ite_true, Prod.fst_swap, Prod.snd_swap]
  ring

theorem ordinary_factor {v : V} (hv : v ≠ r) (hb : v ∈ B) (i : ReplicaIndex G K v) :
    factor f k B A r v i.swap = factor f k B A r v i := by
  simp only [factor, ite_eq_right hv, ite_eq_left hb, Prod.fst_swap, Prod.snd_swap, mul_comm]

variable [Fintype V]

def weight (B A : Finset V) (r : V) (l : ReplicaLabels G K) : ℂ :=
  ∏ v, factor f k B A r v (replicaAtSite v l)

theorem weight_exchange (hs : Stable H (marked l) r A S) (hl : Compatible A l) (hb : S ⊆ B) :
    weight f k B A r (exchange S l) = -weight f k B A r l := by
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r),
      ← Finset.prod_erase_mul _ (fun v ↦ factor f k B A r v (replicaAtSite v l)) (Finset.mem_univ r),
      exchange_at_mem hs hl hs.1, root_factor, mul_neg]
  congr 2
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  by_cases h : v ∈ S
  · rw [exchange_at_mem hs hl h, ordinary_factor f k (Finset.ne_of_mem_erase hv) (hb h)]
  · rw [exchange_outside l h]

/-- A nonzero product of site factors with the identity at inactive
vertices forces every marked edge to have two active endpoints. -/
theorem compatible_of_product (p : V → ℂ)
    (hi : ∀ v ∉ A, p v = unitCoeff v (replicaAtSite v l).1 * unitCoeff v (replicaAtSite v l).2)
    (hw : ∏ v, p v ≠ 0) : Compatible A l := by
  have h (v : V) (hv : v ∉ A) (e : IncidentEdge G v) : l e.val = (0, 0) := by
    have hn : p v ≠ 0 := fun hz ↦ hw (Finset.prod_eq_zero (Finset.mem_univ v) hz)
    rw [hi v hv, mul_ne_zero_iff] at hn
    have zero (i : SiteIndex G K v) (hi : unitCoeff v i ≠ 0) : i = 0 := by
      by_contra hne
      exact hi (ite_eq_right hne)
    exact Prod.ext (congrFun (zero _ hn.1) e) (congrFun (zero _ hn.2) e)
  intro e he
  constructor
  · by_contra hv
    exact he (h _ hv ⟨e, Or.inl rfl⟩)
  · by_contra hv
    exact he (h _ hv ⟨e, Or.inr rfl⟩)

theorem compatible_of_weight (hr : r ∈ A) (hw : weight f k B A r l ≠ 0) :
    Compatible A l := by
  refine compatible_of_product (fun v ↦ factor f k B A r v (replicaAtSite v l)) ?_ hw
  intro v hv
  have hvr : v ≠ r := fun h ↦ hv (h.symm ▸ hr)
  simp only [factor, ite_eq_right hvr, ite_eq_right hv]

theorem weight_neg (hr : r ∈ A) (hs : Stable H (marked l) r A S) (hb : S ⊆ B) :
    weight f k B A r (exchange S l) = -weight f k B A r l := by
  by_cases hl : Compatible A l
  · exact weight_exchange f k hs hl hb
  have hz : weight f k B A r l = 0 :=
    Classical.byContradiction fun hn ↦ hl (compatible_of_weight f k hr hn)
  rw [hz, neg_zero]
  by_contra hn
  have h := exchange_compatible S (compatible_of_weight f k hr hn)
  rw [exchange_twice] at h
  exact hl h

open scoped Classical in
/-- All terms whose own selected cluster lies in the ball cancel.
The involution depends on the labels, but preserves their marked bonds. -/
theorem interior_cancel (hH : Monotone H) (hr : r ∈ A) (B : Finset V) :
    ∑ l ∈ Finset.univ.filter (fun l : ReplicaLabels G K ↦ cluster H (marked l) r A ⊆ B),
      weight f k B A r l = 0 := by
  let flip (l : ReplicaLabels G K) := exchange (cluster H (marked l) r A) l
  have hsign (l : ReplicaLabels G K) (h : cluster H (marked l) r A ⊆ B) :
      weight f k B A r (flip l) = -weight f k B A r l :=
    weight_neg f k hr (cluster_stable hH) h
  refine Finset.sum_involution (fun l _ ↦ flip l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [hsign l (Finset.mem_filter.mp hl).2, add_neg_cancel]
  · intro l hl hn heq
    have h := hsign l (Finset.mem_filter.mp hl).2
    rw [heq] at h
    exact hn (by linear_combination h / 2)
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold flip
      rw [exchange_marked]
      exact (Finset.mem_filter.mp hl).2⟩
  · intro l _
    unfold flip
    rw [exchange_marked, exchange_twice]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
