import PEPSProofs.CheckerboardSevenMarkedExterior

/-! Split two sets of labels by the internal edges of S. The only possible
auxiliary configuration for a nonzero product is the zero configuration.
This avoids a counting factor for edges outside the two summation regions. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open ManyBody (Edge)
open scoped Classical

variable {L K : ℕ} [NeZero L] [Fact (1 < L)] [NeZero K]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "Labels" => ReplicaLabels (torusGraph L L) K
variable {S B : Finset (TorusVertex L L)} {r : TorusVertex L L}
variable {a b l : ReplicaLabels (torusGraph L L) K}

def splice (S : Finset TV) (a b : Labels) : Labels :=
  fun e ↦ if edgeInside S e then a e else b e

omit [NeZero K] in
theorem splice_twice (S : Finset TV) (a b : Labels) :
    splice S (splice S a b) (splice S b a) = a := by
  funext e
  simp only [splice]
  split <;> rfl

def rearrange (S : Finset TV) : Labels × Labels ≃ Labels × Labels where
  toFun z := (splice S z.1 z.2, splice S z.2 z.1)
  invFun z := (splice S z.1 z.2, splice S z.2 z.1)
  left_inv z := Prod.ext (splice_twice S z.1 z.2) (splice_twice S z.2 z.1)
  right_inv z := Prod.ext (splice_twice S z.1 z.2) (splice_twice S z.2 z.1)

omit [NeZero K] in
theorem splice_outside (a b : Labels) {v : TV} (hv : v ∉ S) :
    replicaAtSite v (splice S a b) = replicaAtSite v b := by
  have h (e : IncidentEdge Γ v) : splice S a b e.val = b e.val := by
    refine ite_eq_right fun he ↦ hv ?_
    rcases e.property with ha | hb
    · exact ha ▸ he.1
    · exact hb ▸ he.2
  apply Prod.ext <;> funext e <;> simp only [replicaAtSite, atSite, h]

def CutFree (S : Finset TV) (l : Labels) : Prop :=
  ∀ e, edgeTouches S e → l e ≠ (0, 0) → edgeInside S e

theorem splice_inside (ha : CutFree S a) (hb : CutFree S b) {v : TV} (hv : v ∈ S) :
    replicaAtSite v (splice S a b) = replicaAtSite v a := by
  have h (e : IncidentEdge Γ v) : splice S a b e.val = a e.val := by
    have ht : edgeTouches S e.val := (incidentToTouch (G := Γ) ⟨v, hv⟩ e).property
    unfold splice
    split
    · rfl
    · rename_i he
      exact (not_not.mp (mt (hb _ ht) he)).trans (not_not.mp (mt (ha _ ht) he)).symm
  apply Prod.ext <;> funext e <;> simp only [replicaAtSite, atSite, h]

theorem splice_support (S : Finset TV) (r : TV) (a b : Labels) :
    support S r (splice S a b) = S ↔ support S r a = S := by
  have hm (x : TV) (hx : x ∈ S) (y : TV) (hy : y ∈ S) :
      marked (splice S a b) x y ↔ marked a x y := by
    refine exists_congr fun h ↦ ?_
    have he : edgeInside S (Edge.ofAdj h) := by
      rcases Edge.ofAdj_endpoints h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        simp only [edgeInside, hu, hv, hx, hy, and_self]
    rw [splice, ite_eq_left he]
  have mono : Monotone (checkerboardSevenFaceHalo (L := L)) :=
    fun _ _ h ↦ checkerboardSevenFaceHalo_mono h
  exact ⟨fun h ↦ internal_congr mono h (fun x hx y hy ↦ (hm x hx y hy).mp),
    fun h ↦ internal_congr mono h (fun x hx y hy ↦ (hm x hx y hy).mpr)⟩

variable (f k : Coefficients (torusGraph L L) K)

def coreWeight (B S : Finset TV) (r : TV) (l : Labels) : ℂ :=
  if support S r l = S then weight f k B S r l else 0

def outerFactor (B S : Finset TV) (l : Labels) (v : TV) : ℂ :=
  if v ∈ exterior S then paired f B l v
  else unitCoeff v (replicaAtSite v l).1 * unitCoeff v (replicaAtSite v l).2

def outerWeight (B S : Finset TV) (l : Labels) : ℂ :=
  ∏ v, outerFactor f B S l v

theorem outer_sum (B S : Finset TV) :
    ∑ l, outerWeight f B S l =
      contract (restrictTo f (exterior S)) * contract (restrictTo f (B ∩ exterior S)) := by
  rw [contract_pair]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases h : v ∈ exterior S <;>
    simp only [outerFactor, paired, restrictTo, Finset.mem_inter, h, and_true, and_false,
      ite_true, ite_false]

theorem outer_compatible (hw : outerWeight f B S l ≠ 0) : Compatible (exterior S) l := by
  refine compatible_of_product (outerFactor f B S l) ?_ hw
  intro v hv
  exact ite_eq_right hv

theorem no_touch (hc : Compatible (exterior S) l) (e : Edge Γ) (ht : edgeTouches S e) :
    l e = (0, 0) := by
  by_contra he
  have h := hc e he
  rcases ht with hx | hy
  · exact Finset.disjoint_left.mp (exterior_disjoint S) h.1 hx
  · exact Finset.disjoint_left.mp (exterior_disjoint S) h.2 hy

theorem auxiliary_zero (hr : r ∈ S)
    (hw : coreWeight f k B S r (splice S a b) * outerWeight f B S (splice S b a) ≠ 0) :
    b = 0 := by
  obtain ⟨hi, he⟩ := mul_ne_zero_iff.mp hw
  unfold coreWeight at hi
  split at hi
  · have hc := compatible_of_weight f k hr hi
    have hx := outer_compatible f he
    funext e
    by_cases h : edgeInside S e
    · have hz := no_touch hx e (Or.inl h.1)
      rwa [splice, ite_eq_left h] at hz
    · have hz := not_not.mp (mt (hc e) h)
      rwa [splice, ite_eq_right h] at hz
  · exact absurd rfl hi

theorem cut_free_of_outer (ho : outerWeight f B S (splice S 0 l) ≠ 0) :
    CutFree S l := by
  intro e ht hn
  by_contra h
  have hz := no_touch (outer_compatible f ho) e ht
  rw [splice, ite_eq_right h] at hz
  exact hn hz

theorem idle_zero (v : TV) :
    unitCoeff v (replicaAtSite v (0 : Labels)).1 * unitCoeff v (replicaAtSite v (0 : Labels)).2 = 1 := by
  change unitCoeff v (0 : SiteIndex Γ K v) * unitCoeff v (0 : SiteIndex Γ K v) = 1
  simp only [unitCoeff, ite_true, one_mul]

theorem site_split (hr : r ∈ S) (hc : CutFree S l) (B : Finset TV) (v : TV) :
    factor f k B S r v (replicaAtSite v (splice S l 0)) * outerFactor f B S (splice S 0 l) v =
      if v ∈ exterior S then paired f B l v else factor f k B S r v (replicaAtSite v l) := by
  have hz : CutFree S (0 : Labels) := fun _ _ hn ↦ absurd rfl hn
  by_cases hv : v ∈ S
  · have hn := Finset.disjoint_right.mp (exterior_disjoint S) hv
    rw [outerFactor, ite_eq_right hn, ite_eq_right hn, splice_inside hc hz hv,
      splice_inside hz hc hv, idle_zero, mul_one]
  have hvr : v ≠ r := fun h ↦ hv (h.symm ▸ hr)
  have hout : replicaAtSite v (splice S 0 l) = replicaAtSite v l := splice_outside _ _ hv
  have hf : factor f k B S r v (replicaAtSite v (splice S l 0)) = 1 := by
    rw [splice_outside _ _ hv]
    simp only [factor, ite_eq_right hvr, ite_eq_right hv, idle_zero]
  rw [hf, one_mul, outerFactor]
  unfold paired
  simp only [hout, factor, ite_eq_right hvr, ite_eq_right hv]

theorem weight_split (hr : r ∈ S) (B : Finset TV) (l : Labels) :
    coreWeight f k B S r (splice S l 0) * outerWeight f B S (splice S 0 l) =
      resummed f k B S r l := by
  unfold coreWeight resummed
  have hsp := splice_support S r l 0
  by_cases hi : Isolated S r l
  · rw [ite_eq_left hi, ite_eq_left (hsp.mpr hi.1), weight, outerWeight, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun v _ ↦ site_split f k hr hi.2 B v)
  rw [ite_eq_right hi]
  by_cases hs : support S r l = S
  · have hz : outerWeight f B S (splice S 0 l) = 0 := by
      by_contra hn
      exact hi ⟨hs, cut_free_of_outer f hn⟩
    rw [hz, mul_zero]
  · rw [ite_eq_right (mt hsp.mp hs), zero_mul]

theorem sum_split (hr : r ∈ S) (B : Finset TV) :
    ∑ l, resummed f k B S r l =
      (∑ a, coreWeight f k B S r a) *
        (contract (restrictTo f (exterior S)) * contract (restrictTo f (B ∩ exterior S))) := by
  let p (z : Labels × Labels) := coreWeight f k B S r z.1 * outerWeight f B S z.2
  have hp : (∑ z, p z) = (∑ a, coreWeight f k B S r a) * ∑ b, outerWeight f B S b := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [p, Finset.mul_sum]
  rw [← outer_sum f B S, ← hp, ← (rearrange S).sum_comp p, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (0 : Labels) (Finset.mem_univ _)]
  · exact (weight_split f k hr B l).symm
  · intro b _ hb
    by_contra h
    exact hb (auxiliary_zero f k hr h)

/-- The two exterior networks are over X and B ∩ X, for X the complement
of the selected faces, including vertices adjacent to S outside the halo. -/
theorem det_factor (hr : r ∈ B) :
    det f k B r = ∑ S ∈ exteriorRootComponents Γ B r,
      (∑ l, coreWeight f k B S r l) *
        (contract (restrictTo f (exterior S)) * contract (restrictTo f (B ∩ exterior S))) := by
  rw [det_resummed f k hr]
  exact Finset.sum_congr rfl fun S hs ↦ sum_split f k ((mem_exteriorRootComponents Γ B r S).mp hs).1 B

end PEPSProofs.ReadoutBorn.CheckerboardSeven
