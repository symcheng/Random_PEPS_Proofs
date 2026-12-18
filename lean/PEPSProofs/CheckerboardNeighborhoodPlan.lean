import PEPSProofs.BornTiltDeletionRecursion
import PEPSProofs.BornTiltSupportAssembly
import PEPSProofs.ReadoutDeletionOrder
import PEPSProofs.ReadoutContourCountFiniteDDilationTorusStep
import PEPSProofs.ReadoutDeletionTorusOrder

/-! Delete a closed neighbourhood in the order induced by a peeling of
the support. The centre of each new block determines which one-leg
estimate can be used. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardPlan

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞}

/-- Start after deleting R and finish after deleting W. -/
def Budget (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (R W : Finset V) (b : ℝ≥0∞) : Prop :=
  ∃ P : BornTiltDeletionPlan G (Finset.univ \ R) (Finset.univ \ W), P.cost c ≤ b

variable {R U W : Finset V} {b a A F C : ℝ≥0∞}

theorem Budget.mono (h : Budget c R W b) (hb : b ≤ a) : Budget c R W a := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, hP.trans hb⟩

/-- Prepend one genuine deletion, keeping the existing tail and its cost. -/
theorem Budget.step {v : V} (hv : v ∉ U) (S : Finset (IncidentEdge G v))
    (hS : BornCommonClosed v (Finset.univ \ insert v U) S)
    (hc : c v (Finset.univ \ insert v U) S ≤ a)
    (tail : Budget c (insert v U) W b) : Budget c U W (a * b) := by
  obtain ⟨P, hp⟩ := tail
  have he : Finset.univ \ U = insert v (Finset.univ \ insert v U) := by
    ext w
    by_cases h : w = v
    · simp [h, hv]
    · simp [h]
  unfold Budget
  rw [he]
  refine ⟨.step v (by simp) S hS P, ?_⟩
  rw [BornTiltDeletionPlan.cost]
  exact mul_le_mul' hc hp

/-- Use only legs from R even if some other members of the block
have been deleted already. This fixes the charge before ordering the block. -/
theorem Budget.contacts {v : V} (hRU : R ⊆ U) (hv : v ∉ U)
    (hp : 0 < supportDegree G R v)
    (hc : ∀ Z S, v ∉ Z → BornCommonClosed v Z S → 0 < S.card →
      c v Z S ≤ (if S.card = 1 then a else 1) * C)
    (tail : Budget c (insert v U) W b) :
    Budget c U W (((if supportDegree G R v = 1 then a else 1) * C) * b) := by
  let S := deletionPredecessorLegs (G := G) (H := G) R v
  have hcard : S.card = supportDegree G R v := deletionPredecessorLegs_card le_rfl R v
  have hS : BornCommonClosed v (Finset.univ \ insert v U) S := by
    intro e he
    obtain ⟨w, hn, hout, hw⟩ := deletionPredecessorLegs_closed (G := G) (H := G)
      R Finset.univ v e he
    refine ⟨w, hn, fun h ↦ hout ?_, hw⟩
    exact Finset.sdiff_subset_sdiff_right Finset.univ (hRU.trans (Finset.subset_insert v U)) h
  apply Budget.step hv S hS _ tail
  rw [← hcard]
  exact hc _ _ (by simp) hS (by rwa [hcard])

/-- A block of fresh sites contributes once per site and once per
site with exactly one contact. The continuation is unrestricted. -/
theorem Budget.block {T : Finset V} (hd : Disjoint R T)
    (hp : ∀ v ∈ T, 0 < supportDegree G R v)
    (hc : ∀ v ∈ T, ∀ Z S, v ∉ Z → BornCommonClosed v Z S → 0 < S.card →
      c v Z S ≤ (if S.card = 1 then a else 1) * C)
    (tail : Budget c (R ∪ T) W b) :
    Budget c R W (a ^ (T.filter fun v ↦ supportDegree G R v = 1).card * C ^ T.card * b) := by
  induction T using Finset.induction_on generalizing b with
  | empty => simpa using tail
  | @insert v T hv ih =>
    obtain ⟨hvR, hRT⟩ := Finset.disjoint_insert_right.mp hd
    rw [Finset.union_insert] at tail
    have hnext := Budget.contacts (Finset.subset_union_left (s₁ := R) (s₂ := T))
      (show v ∉ R ∪ T by simp [hvR, hv]) (hp v (Finset.mem_insert_self _ _))
      (hc v (Finset.mem_insert_self _ _)) tail
    have h := ih hRT (fun w hw ↦ hp w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hc w (Finset.mem_insert_of_mem hw)) hnext
    apply h.mono
    have hn : v ∉ T.filter (fun y ↦ supportDegree G R y = 1) :=
      fun h ↦ hv (Finset.mem_filter.mp h).1
    rw [Finset.card_insert_of_notMem hv, pow_succ, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem hn, pow_succ]
      exact le_of_eq (by ac_rfl)
    · rw [one_mul]
      exact le_of_eq (by ac_rfl)

/-- The expensive one-leg price applies only to target sites in K.
The prefix may be measured independently of K. -/
structure Charges (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (K : Finset V) (A F C : ℝ≥0∞) : Prop where
  independent : ∀ x ∈ K, ∀ y ∈ K, ¬G.Adj x y
  oneA : 1 ≤ A
  oneF : 1 ≤ F
  oneC : 1 ≤ C
  single : ∀ v U S, v ∉ U → BornCommonClosed v U S → S.card = 1 →
    c v U S ≤ (if v ∈ K then A * F else A) * C
  many : ∀ v U S, v ∉ U → BornCommonClosed v U S → 2 ≤ S.card → c v U S ≤ C

variable {K : Finset V}

/-- The geometry needed at one extension of the support. -/
def Contacts (G : SimpleGraph V) [DecidableRel G.Adj] (R T : Finset V) (i : ℕ) : Prop :=
  (∀ v ∈ T, 0 < supportDegree G R v) ∧
    (T.filter fun v ↦ supportDegree G R v = 1).card ≤ i

omit [LinearOrder V] in
theorem degree_contacts [DecidableEq V] (R : Finset V) (y : V) :
    supportDegree G R y = (G.neighborFinset y ∩ R).card := by
  unfold supportDegree
  congr 1
  ext z
  simp [and_comm]

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem torus_contacts {J : SimpleGraph TV} [DecidableRel J.Adj] (hJ : J ≤ Γ)
    (S : Finset TV) (x : TV) (hp : 0 < supportDegree J S x) :
    let R := closedSupportNeighborhood Γ S
    x ∈ R ∧ Contacts Γ R ((Γ).neighborFinset x \ R)
      (if supportDegree J S x = 1 then 1 else 0) := by
  obtain ⟨hx, bad, _, hb, h⟩ := torus_closedNeighborhood_contacts J hJ S x hp
  refine ⟨hx, ?_, (Finset.card_le_card ?_).trans hb⟩
  · intro y hy
    have hc := h y hy
    rw [degree_contacts]
    split at hc <;> omega
  · intro y hy
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    have hc := h y hy
    rw [degree_contacts] at he
    split at hc <;> first | assumption | omega

/-- The root may select no legs. Its four neighbours have one leg
each and can all be charged at the higher price. -/
theorem Budget.root {j : ℕ} {r : V} {B : ℝ≥0∞} (h : Charges c K A F C)
    (hd : (G.neighborFinset r).card = 4) (hr : c r (Finset.univ.erase r) ∅ ≤ B)
    (tail : Budget c (closedSupportNeighborhood G {r}) W b) :
    Budget c ∅ W (B * (A * F) ^ 4 *
      (A ^ (0 : ℕ) * F ^ j * C ^ (closedSupportNeighborhood G {r}).card) * b) := by
  let T := G.neighborFinset r
  have hn : closedSupportNeighborhood G {r} = {r} ∪ T := by
    ext y
    simp [T, mem_closedSupportNeighborhood_iff]
  rw [hn] at tail ⊢
  have disj : Disjoint ({r} : Finset V) T := by simp [T]
  have hp (y) (hy : y ∈ T) : 0 < supportDegree G {r} y :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨by simp, ((G.mem_neighborFinset r y).mp hy).symm⟩⟩
  have u := Budget.block disj hp (fun y _ Z S hy hs hpos ↦ show
      c y Z S ≤ (if S.card = 1 then A * F else 1) * C by
    split
    next h₁ =>
      refine (h.single y Z S hy hs h₁).trans (mul_le_mul' ?_ le_rfl)
      split
      · exact le_rfl
      · exact le_mul_of_one_le_right' h.oneF
    next h₁ =>
      rw [one_mul]
      exact h.many y Z S hy hs (by omega)) tail
  have rootCost : c r (Finset.univ \ insert r ∅) ∅ ≤ B := by
    change c r (Finset.univ \ {r}) ∅ ≤ B
    rwa [Finset.sdiff_singleton_eq_erase]
  have v := Budget.step (by simp : r ∉ (∅ : Finset V)) ∅ (by simp [BornCommonClosed]) rootCost u
  apply v.mono
  rw [Finset.card_union_of_disjoint disj, pow_zero, one_mul]
  have hm := (Finset.card_filter_le T fun y ↦ supportDegree G {r} y = 1).trans hd.le
  calc
    _ ≤ B * ((A * F) ^ (4 : ℕ) * (F ^ j *
          C ^ (({r} : Finset V).card + T.card)) * b) := by
      refine mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul'
        (pow_le_pow_right' (one_le_mul_of_one_le_of_one_le h.oneA h.oneF) hm) ?_) le_rfl)
      exact (pow_le_pow_right' h.oneC (Nat.le_add_left _ _)).trans
        (le_mul_of_one_le_left' (one_le_pow₀ h.oneF))
    _ = _ := by ac_rfl

variable [Fact (2 < L)]

/-- Keep the sparse opening on S itself. This makes its one-predecessor
count available both for the spin sum and for the cost of the ring. -/
theorem torus_order [d : DecidableEq TV] (S : Finset TV) (r : S)
    (hS : ((Γ).induce (S : Set TV)).Connected) :
    ∃ (J : SimpleGraph TV) (dec : DecidableRel J.Adj) (k : ℕ),
      @RootedPeeling _ d J dec r.val S k ∧
      (2 * k + 4) * L ≤ supportBoundaryCount Γ S * L + 4 * S.card ∧
      ∀ (P : Finset TV) x, 0 < @supportDegree _ J dec P x →
        let R := closedSupportNeighborhood Γ P
        x ∈ R ∧ Contacts Γ R ((Γ).neighborFinset x \ R)
          (if @supportDegree _ J dec P x = 1 then 1 else 0) := by
  have he : d = TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  subst d
  obtain ⟨J, dec, k, hJ, hp, hk⟩ := torus_rootedDeletionPeeling S r hS
  let _ : DecidableRel J.Adj := dec
  exact ⟨J, dec, k, hp, hk, torus_contacts hJ⟩

/-- A partial plan has deleted U. It pays C once per site and a
factor a for the selected one-leg prices, independently of the tail. -/
def Paid (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (C : ℝ≥0∞) (U W : Finset V) (a : ℝ≥0∞) : Prop :=
  ∀ {z : ℝ≥0∞}, Budget c U W z → Budget c ∅ W (a * C ^ U.card * z)

theorem Paid.mono (h : Paid c C U W a) (hab : a ≤ b) : Paid c C U W b := by
  intro z tail
  exact (h tail).mono (mul_le_mul' (mul_le_mul' hab le_rfl) le_rfl)

theorem Paid.add {v : V} (p : Paid c C U W a) (hv : v ∉ U)
    (hp : 0 < supportDegree G U v)
    (h : ∀ Z S, v ∉ Z → BornCommonClosed v Z S → 0 < S.card →
      c v Z S ≤ (if S.card = 1 then b else 1) * C) :
    Paid c C (insert v U) W (a * (if supportDegree G U v = 1 then b else 1)) := by
  intro z tail
  apply (p (Budget.contacts (Finset.Subset.refl U) hv hp h tail)).mono
  rw [Finset.card_insert_of_notMem hv, pow_succ]
  exact le_of_eq (by ac_rfl)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Charges.leg {v : V} (h : Charges c K A F C) {Z : Finset V} {S : Finset (IncidentEdge G v)}
    (hv : v ∉ Z) (hs : BornCommonClosed v Z S) (hp : 0 < S.card) :
    c v Z S ≤ (if S.card = 1 then (if v ∈ K then A * F else A) else 1) * C := by
  split
  next hi => exact h.single v Z S hv hs hi
  next hi => rw [one_mul]; exact h.many v Z S hv hs (by omega)

theorem Paid.block {T : Finset V} (p : Paid c C U W a) (h : Charges c K A F C)
    (hd : Disjoint U T) (hm : ∀ v ∈ T, 1 < supportDegree G U v) :
    Paid c C (U ∪ T) W a := by
  intro z tail
  have ht : (T.filter fun v ↦ supportDegree G U v = 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
    exact (hm v hv).ne he.symm
  have hb := Budget.block (a := A * F) (C := C) hd
    (fun v hv ↦ Nat.zero_lt_of_lt (hm v hv)) (fun v _ Z S hv hS hp ↦ by
      refine (h.leg hv hS hp).trans (mul_le_mul' ?_ le_rfl)
      split
      · split
        · exact le_rfl
        · exact le_mul_of_one_le_right' h.oneF
      · exact le_rfl) tail
  rw [ht, Finset.card_empty, pow_zero, one_mul] at hb
  apply (p hb).mono
  rw [Finset.card_union_of_disjoint hd, pow_add]
  exact le_of_eq (by ac_rfl)

theorem Paid.cheap {v x : V} (p : Paid c C U W a) (h : Charges c K A F C)
    (hvK : v ∉ K) (hx : x ∈ U) (e : G.Adj v x) : Paid c C (insert v U) W (a * A) := by
  by_cases hv : v ∈ U
  · rw [Finset.insert_eq_of_mem hv]
    exact p.mono (le_mul_of_one_le_right' h.oneA)
  have hp : 0 < supportDegree G U v :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, e⟩⟩
  refine Paid.mono (p.add hv hp (fun _ _ hz hs ht ↦ h.leg hz hs ht)) ?_
  refine mul_le_mul' le_rfl ?_
  rw [ite_eq_right hvK]
  split
  · exact le_rfl
  · exact h.oneA

/-- When the centre x is not a leaf, use a corner z outside K
before the last neighbour y. This gives y two closed legs. -/
theorem Paid.corner {x y : V} (p : Paid c C U W a) (h : Charges c K A F C)
    (hx : x ∈ U) (hy : y ∉ U) (hyK : y ∈ K) (ey : G.Adj x y)
    (hW : insert y U ⊆ W)
    (hc : ∃ t z, t ∈ U ∧ z ≠ x ∧ G.Adj y z ∧ G.Adj t z ∧ z ∈ W) :
    ∃ U', insert y U ⊆ U' ∧ U' ⊆ W ∧ Paid c C U' W (a * A) := by
  obtain ⟨t, z, ht, hzx, eyz, etz, hz⟩ := hc
  have hzK : z ∉ K := fun h' ↦ h.independent y hyK z h' eyz
  have h₂ : 1 < supportDegree G (insert z U) y :=
    Finset.one_lt_card.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, eyz⟩,
      x, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, ey.symm⟩, hzx⟩
  have hny : y ∉ insert z U := by simp [eyz.ne, hy]
  refine ⟨insert y (insert z U), Finset.insert_subset_insert y (Finset.subset_insert z U), ?_, ?_⟩
  · rw [Finset.insert_comm]
    exact Finset.insert_subset hz hW
  refine Paid.mono (Paid.add (p.cheap h hzK ht etz.symm) hny (by omega : 0 < supportDegree G (insert z U) y)
    (fun _ _ hw hs hi ↦ h.leg hw hs hi)) ?_
  rw [ite_eq_right h₂.ne', mul_one]

/-- Only a centre outside the target with at most one neighbour
in the final support can require the extra one-leg charge. -/
def leaf (G : SimpleGraph V) [DecidableRel G.Adj] (K S : Finset V) (x : V) : ℕ :=
  if x ∈ K then 0 else if supportDegree G S x ≤ 1 then 1 else 0

def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (K S P : Finset V) : ℕ :=
  ((P \ K).filter fun x ↦ supportDegree G S x ≤ 1).card

def Corners (G : SimpleGraph V) [DecidableRel G.Adj] (S W : Finset V) (x : V) : Prop :=
  ∀ y, G.Adj x y → 1 < supportDegree G S x →
    ∃ t z, G.Adj x t ∧ t ≠ y ∧ z ≠ x ∧ G.Adj y z ∧ G.Adj t z ∧ z ∈ W

variable {S : Finset V}

theorem Paid.last {x y : V} (p : Paid c C U W a) (h : Charges c K A F C)
    (hx : x ∈ U) (hy : y ∉ U) (ey : G.Adj x y) (hW : insert y U ⊆ W)
    (rest : ∀ t, G.Adj x t → t ≠ y → t ∈ U) (hc : Corners G S W x) :
    ∃ U', insert y U ⊆ U' ∧ U' ⊆ W ∧ Paid c C U' W (a * A * F ^ leaf G K S x) := by
  by_cases hyK : y ∈ K
  · have hxK : x ∉ K := fun hk ↦ h.independent x hk y hyK ey
    by_cases hleaf : supportDegree G S x ≤ 1
    · have hp : 0 < supportDegree G U y :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ey.symm⟩⟩
      refine ⟨insert y U, Finset.Subset.refl _, hW, ?_⟩
      refine Paid.mono (p.add hy hp (fun _ _ hv hs hi ↦ h.leg hv hs hi)) ?_
      rw [leaf, ite_eq_right hxK, ite_eq_left hleaf, pow_one, mul_assoc, ite_eq_left hyK]
      refine mul_le_mul' le_rfl ?_
      split
      · exact le_rfl
      · exact one_le_mul_of_one_le_of_one_le h.oneA h.oneF
    obtain ⟨t, z, ht, hty, hz, ez, et, hw⟩ := hc y ey (by omega)
    rw [leaf, ite_eq_right hxK, ite_eq_right hleaf, pow_zero, mul_one]
    exact p.corner h hx hy hyK ey hW ⟨t, z, rest t ht hty, hz, ez, et, hw⟩
  exact ⟨insert y U, Finset.Subset.refl _, hW,
    Paid.mono (p.cheap h hyK hx ey.symm) (le_mul_of_one_le_right' (one_le_pow₀ h.oneF))⟩

theorem Contacts.enlarge {x : V} {i : ℕ} (hRU : R ⊆ U)
    (h : Contacts G R (G.neighborFinset x \ R) i) :
    Contacts G U (G.neighborFinset x \ U) i := by
  have sub := Finset.sdiff_subset_sdiff_right (G.neighborFinset x) hRU
  have more (v) : supportDegree G R v ≤ supportDegree G U v :=
    Finset.card_le_card (Finset.filter_subset_filter _ hRU)
  refine ⟨fun v hv ↦ (h.1 v (sub hv)).trans_le (more v), (Finset.card_le_card ?_).trans h.2⟩
  intro v hv
  obtain ⟨hv, hd⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨sub hv, le_antisymm ((more v).trans hd.le) (h.1 v (sub hv))⟩

theorem Paid.ring {x : V} {i : ℕ} (p : Paid c C U W a) (h : Charges c K A F C)
    (hx : x ∈ U) (hU : U ⊆ W) (hN : G.neighborFinset x ⊆ W)
    (hi : i ≤ 1) (hs : Contacts G U (G.neighborFinset x \ U) i)
    (hc : Corners G S W x) :
    ∃ U', U ∪ G.neighborFinset x ⊆ U' ∧ U' ⊆ W ∧
      Paid c C U' W (a * A ^ i * F ^ leaf G K S x) := by
  let T := G.neighborFinset x \ U
  let Y := T.filter fun y ↦ supportDegree G U y = 1
  have hd : Disjoint U T := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 h₁
  have hw : U ∪ T ⊆ W := Finset.union_subset hU (Finset.sdiff_subset.trans hN)
  have he : U ∪ G.neighborFinset x = U ∪ T := by
    ext t
    simp only [T, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he]
  by_cases hex : Y.Nonempty
  · obtain ⟨y, hy⟩ := hex
    have hiy : i = 1 := le_antisymm hi ((Finset.card_pos.mpr ⟨y, hy⟩).trans_le hs.2)
    have hym := (Finset.mem_filter.mp hy).1
    have ey := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hym).1
    have hyU := (Finset.mem_sdiff.mp hym).2
    have hm (v) (hv : v ∈ T.erase y) : 1 < supportDegree G U v := by
      obtain ⟨hvy, hv⟩ := Finset.mem_erase.mp hv
      have hne : supportDegree G U v ≠ 1 := fun eq ↦
        hvy (Finset.card_le_one.mp (hs.2.trans hi) v (Finset.mem_filter.mpr ⟨hv, eq⟩) y hy)
      exact lt_of_le_of_ne (hs.1 v hv) hne.symm
    have hp : Paid c C (U ∪ T.erase y) W a :=
      Paid.block p h (Disjoint.mono_right (Finset.erase_subset y T) hd) hm
    have hu : U ∪ T = insert y (U ∪ T.erase y) := by
      rw [← Finset.union_insert, Finset.insert_erase hym]
    rw [hu] at hw ⊢
    rw [hiy, pow_one]
    refine Paid.last hp h (Finset.mem_union_left _ hx) (by simp [hyU]) ey hw ?_ hc
    intro t et hty
    by_cases ht : t ∈ U
    · exact Finset.mem_union_left _ ht
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨hty, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x t).mpr et, ht⟩⟩)
  have hm (v) (hv : v ∈ T) : 1 < supportDegree G U v :=
    lt_of_le_of_ne (hs.1 v hv) fun he ↦ hex ⟨v, Finset.mem_filter.mpr ⟨hv, he.symm⟩⟩
  exact ⟨U ∪ T, Finset.Subset.refl _, hw, Paid.mono (p.block h hd hm)
    ((le_mul_of_one_le_right' (one_le_pow₀ h.oneA)).trans
      (le_mul_of_one_le_right' (one_le_pow₀ h.oneF)))⟩

omit [Fintype V] in
theorem leaves_insert {x : V} {P : Finset V} (hx : x ∉ P) :
    leaves G K S (insert x P) = leaves G K S P + leaf G K S x := by
  unfold leaves leaf
  split
  next hK => rw [Finset.insert_sdiff_of_mem _ hK, Nat.add_zero]
  next hK =>
    rw [Finset.insert_sdiff_of_notMem _ hK, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem]
      simp [hx]
    · rw [Nat.add_zero]

/-- The deleted set U can include a corner from a later layer. Counting
its actual size means that each site pays the base cost exactly once. -/
theorem Paid.peeling {J : SimpleGraph V} [DecidableRel J.Adj] {r : V} {P : Finset V}
    {k : ℕ} {B : ℝ≥0∞} (h : Charges c K A F C)
    (hd : (G.neighborFinset r).card = 4) (hr : c r (Finset.univ.erase r) ∅ ≤ B)
    (geom : ∀ (Q : Finset V) x, 0 < supportDegree J Q x →
      let R := closedSupportNeighborhood G Q
      x ∈ R ∧ Contacts G R (G.neighborFinset x \ R) (if supportDegree J Q x = 1 then 1 else 0))
    (corners : ∀ x, Corners G S (closedSupportNeighborhood G S) x)
    (order : RootedPeeling J r P k) (hsub : P ⊆ S) :
    ∃ U, closedSupportNeighborhood G P ⊆ U ∧ U ⊆ closedSupportNeighborhood G S ∧
      Paid c C U (closedSupportNeighborhood G S)
        (B * (A * F) ^ 4 * (A ^ k * F ^ leaves G K S P)) := by
  induction order with
  | root =>
    refine ⟨_, Finset.Subset.refl _, ?_, ?_⟩
    · intro v hv
      rw [mem_closedSupportNeighborhood_iff] at hv ⊢
      rcases hv with hv | ⟨u, hu, he⟩
      · exact Or.inl (hsub hv)
      · exact Or.inr ⟨u, hsub hu, he⟩
    intro b tail
    rw [mul_assoc (B * (A * F) ^ 4) _ (C ^ _)]
    exact Budget.root h hd hr tail
  | @append P k x _ hx hp _ ih =>
    obtain ⟨U, hP, hU, paid⟩ := ih ((Finset.subset_insert x P).trans hsub)
    obtain ⟨hxR, contacts⟩ := geom P x hp
    have hn : G.neighborFinset x ⊆ closedSupportNeighborhood G S := by
      intro t ht
      exact (mem_closedSupportNeighborhood_iff G).mpr (.inr
        ⟨x, hsub (Finset.mem_insert_self _ _), (G.mem_neighborFinset x t).mp ht⟩)
    obtain ⟨U', hu, hw, new⟩ := Paid.ring paid h (hP hxR) hU hn (by split <;> decide)
      (Contacts.enlarge hP contacts) (corners x)
    refine ⟨U', ?_, hw, ?_⟩
    · rw [closedSupportNeighborhood_insert G P hxR]
      exact (Finset.union_subset_union hP Finset.sdiff_subset).trans hu
    rw [leaves_insert hx, pow_add, pow_add]
    exact Paid.mono new (le_of_eq (by ac_rfl))

theorem torus_corners [d : DecidableEq TV] (S : Finset TV) (x : TV) :
    Corners Γ S (closedSupportNeighborhood Γ S) x := by
  have he : d = TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  subst d
  exact fun _ hy hx ↦ torus_side_corner S hy hx

/-- A connected support of size n and perimeter b requires at most
b/2 + 2n/L one-leg charges beyond the root block. Only leaves
outside K can incur the additional factor F. -/
theorem torus_plan (S K : Finset TV) (r : TV) (hr : r ∈ S)
    (hS : ((Γ).induce (S : Set TV)).Connected) :
    letI : DecidableEq TV := LinearOrder.toDecidableEq
    let W := closedSupportNeighborhood Γ S
    let b := supportBoundaryCount Γ S
    ∀ (c : (v : TV) → Finset TV → Finset (IncidentEdge Γ v) → ℝ≥0∞) (B A F C : ℝ≥0∞),
      c r (Finset.univ.erase r) ∅ ≤ B → Charges c K A F C →
      ∃ P : BornTiltDeletionPlan Γ Finset.univ (Finset.univ \ W),
        P.cost c ≤ B * (A * F) ^ 4 *
          (A ^ ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) * F ^ leaves Γ K S S * C ^ (S.card + b)) := by
  intro W b c B A F C hroot h
  let _ : DecidableEq TV := LinearOrder.toDecidableEq
  obtain ⟨J, dec, k, order, hk, geom⟩ := torus_order S ⟨r, hr⟩ hS
  let _ : DecidableRel J.Adj := dec
  have stop : Budget c W W 1 := ⟨.stop _, by rw [BornTiltDeletionPlan.cost]⟩
  obtain ⟨U, hu, hw, paid⟩ := Paid.peeling h (torus_degree_four r) hroot geom
    (torus_corners S) order (Finset.Subset.refl _)
  have he : U = W := Finset.Subset.antisymm hw hu
  subst U
  have u := paid stop
  unfold Budget at u
  rw [Finset.sdiff_empty, mul_one, mul_assoc (B * (A * F) ^ 4) _ (C ^ _)] at u
  obtain ⟨P, hP⟩ := u
  have hl : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hk' : (2 * (k : ℝ) + 4) * L ≤ (b : ℝ) * L + 4 * S.card := by exact_mod_cast hk
  have hk₀ : (k : ℝ) ≤ (b : ℝ) / 2 + 2 * (S.card : ℝ) / L := by
    rw [← le_div_iff₀ hl, add_div, mul_div_cancel_right₀ _ hl.ne'] at hk'
    simp only [div_eq_mul_inv] at hk' ⊢
    linarith
  refine ⟨P, hP.trans (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' ?_ le_rfl)
    (pow_le_pow_right' h.oneC (closedSupportNeighborhood_card_le Γ S))))⟩
  rw [← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_of_exponent_le h.oneA hk₀

/-- A surcharge on the target set is paid exactly once for each
deleted target vertex, regardless of the predecessor order. -/
def adjusted (c : (v : V) → Finset V → Finset (IncidentEdge G v) → ℝ≥0∞)
    (K : Finset V) (R : ℝ≥0∞) (v : V) (U : Finset V) (S : Finset (IncidentEdge G v)) :=
  c v U S * (if v ∈ K then R else 1)

omit [Fintype V] in
theorem cost_adjusted (K : Finset V) (R : ℝ≥0∞) {U T : Finset V}
    (P : BornTiltDeletionPlan G U T) :
    P.cost (adjusted c K R) = P.cost c * R ^ ((U \ T) ∩ K).card := by
  induction P with
  | stop _ => simp [BornTiltDeletionPlan.cost]
  | @step U T v hv S hS P ih =>
    have ht : v ∉ T := fun h ↦ hv (P.final_subset_initial h)
    have hn : v ∉ (U \ T) ∩ K := by simp [hv]
    rw [BornTiltDeletionPlan.cost, BornTiltDeletionPlan.cost, ih,
      Finset.insert_sdiff_of_notMem _ ht, adjusted]
    by_cases hk : v ∈ K
    · rw [Finset.insert_inter_of_mem hk, Finset.card_insert_of_notMem hn, pow_succ,
        ite_eq_left hk]
      ac_rfl
    rw [Finset.insert_inter_of_notMem hk, ite_eq_right hk, mul_one, mul_assoc]

/-- The price bound applies to the genuine graph integral with its
exterior Born density. All local hypotheses use the same prefix data. -/
theorem weighted_bound {p D : ℕ} (hD : D ≠ 0) (hp : 1 < p)
    (S X H K : Finset TV) (y : H → Fin p) (a : K → Fin p)
    (r : TV) (hr : r ∈ S) (hS : ((Γ).induce (S : Set TV)).Connected) (q l : ℝ) :
    letI : DecidableEq TV := LinearOrder.toDecidableEq
    let W := closedSupportNeighborhood Γ S
    let b := supportBoundaryCount Γ S
    ∀ (c : (v : TV) → Finset TV → Finset (IncidentEdge Γ v) → ℝ≥0∞) (B A F C R : ℝ≥0∞),
      c r (Finset.univ.erase r) ∅ ≤ B → Charges c K A F C →
      (∀ (v : TV) (U : Finset TV), v ∉ U → ∀ (T : Finset (IncidentEdge Γ v)),
        BornCommonClosed v U T → ∀ᵐ f ∂gaussianGraphOutsideLaw Γ D p v,
          (∫⁻ g, bornTiltDeletionWeight H K y a X (insert v U) U q l
            ((gaussianGraphSplit Γ D p v).symm (f, g)) ∂gaussianGraphSiteLaw Γ D p v) ≤ adjusted c K R v U T) →
      (∫⁻ z, bornSupportExteriorDensity H y S z *
        bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) q l z
          ∂gaussianGraphLaw Γ D p) ≤
        B * (A * F) ^ 4 *
          (A ^ ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) * F ^ leaves Γ K S S * C ^ (S.card + b) * R ^ (W ∩ K).card) := by
  intro W b c B A F C R hroot h hstep
  let _ : DecidableEq TV := LinearOrder.toDecidableEq
  obtain ⟨P, hP⟩ := torus_plan S K r hr hS c B A F C hroot h
  let E := bornSupportExteriorDensity (G := Γ) (D := D) H y S
  have hout (z z' : gaussianGraphSamples Γ D p)
      (he : ∀ v ∉ Finset.univ \ (Finset.univ \ W), z v = z' v) : E z = E z' :=
    bornSupportExteriorDensity_congr_off hD hp H y S z z' (fun v hv ↦ he v (by simpa using hv))
  have hb := bornTiltDeletionPlan_weighted_bound hD hp H K y a X q l (adjusted c K R) hstep P E
    (bornSupportExteriorDensity_measurable H y S) hout
  rw [bornSupportExteriorDensity_lintegral hD hp H y S, mul_one, cost_adjusted, show Finset.univ \ (Finset.univ \ W) = W by ext; simp] at hb
  rw [← mul_assoc (_ * _ ^ 4)]
  exact hb.trans (mul_le_mul' hP le_rfl)

end PEPSProofs.ReadoutBorn.CheckerboardPlan
