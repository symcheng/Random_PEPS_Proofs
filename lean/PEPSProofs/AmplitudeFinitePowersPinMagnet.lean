import PEPSProofs.AmplitudeFinitePowersPinSigns

/-! Propagation of the signed sum along any path outside the fixed exterior. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}
variable {P S B I : Finset V} {v : V} {k : ℕ}
variable {w : V}

def pinMagnet (X : SiteRows G D 1) (O S : Finset V) (v : V) :=
  ∑ A ∈ S.powerset, spinSign v A * fieldWeight X O A

theorem pinMagnet_step [NeZero D] (X : SiteRows G D 1) (S : Finset V)
    (hu : (D : ℝ)⁻¹ ≤ 1 / 2) (hv : v ∉ O) (hw : w ∉ O) (ha : G.Adj v w) :
    pinMagnet X O S w ≤ 3 * pinMagnet X O S v := by
  let e := Edge.ofAdj ha
  have he : e ∈ freeEdges G O := by
    rcases Edge.ofAdj_endpoints ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [e, freeEdges, h₁, h₂, edgeTouches, hv, hw]
  have h := pin_sign_edge X S hu he _ (spin_character v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by norm_num : (0 : ℝ) ≤ 3))
  rw [Finset.mul_sum, pinMagnet]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  have he' : bondSign e A = spinSign v A * spinSign w A := by
    rcases Edge.ofAdj_endpoints ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [e, bondSign, h₁, h₂, mul_comm]
  simp only [he']
  by_cases h' : v ∈ A <;> simp [spinSign, h']

theorem pinMagnet_outside (X : SiteRows G D 1) (hd : Disjoint O S) (hw : w ∉ S) :
    partialContraction X O ^ 2 ≤ pinMagnet X O S w := by
  have he (A : Finset V) (ha : A ∈ S.powerset) : spinSign w A = 1 :=
    ite_eq_right (Finset.notMem_mono (Finset.mem_powerset.mp ha) hw)
  have hh : fieldWeight X O ∅ = partialContraction X O ^ 2 := by
    rw [fieldWeight, field_id, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hh, pinMagnet]
  refine le_trans ?_ (Finset.single_le_sum (f := fun A ↦ spinSign w A * fieldWeight X O A)
    ?_ (Finset.mem_powerset.mpr (Finset.empty_subset S)))
  · simp [spinSign]
  intro A ha
  rw [he A ha, one_mul]
  exact fieldWeight_nonneg X (hd.mono_right (Finset.mem_powerset.mp ha))

theorem pinMagnet_filled (X : SiteRows G D 1) (hd : Disjoint O (insert v I)) (hv : v ∉ I) :
    let μ := gaussianGraphLaw G D 1
    pinMagnet X O (insert v I) v =
      2 * (∫ x, filled X O I x ^ 2 ∂μ) - ∫ x, filled X O (insert v I) x ^ 2 ∂μ := by
  intro μ
  rw [filled_second X (hd.mono_right (Finset.subset_insert _ _)), filled_second X hd,
    pinMagnet, Finset.sum_powerset_insert hv, Finset.sum_powerset_insert hv,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  have hn := Finset.notMem_mono (Finset.mem_powerset.mp ha) hv
  simp [spinSign, hn]
  ring

def Passage (G : SimpleGraph V) (O I : Finset V) (v : V) (m : ℕ) : Prop :=
  ∃ w ∉ insert v I, ∀ f : V → ℝ,
    (∀ x y, x ∉ O → y ∉ O → G.Adj x y → f y ≤ 3 * f x) → f w ≤ 3 ^ m * f v

theorem Passage.lower [NeZero D] (h : Passage G O I v k) (X : SiteRows G D 1)
    (hd : Disjoint O (insert v I)) (hu : (D : ℝ)⁻¹ ≤ 1 / 2) :
    partialContraction X O ^ 2 ≤ 3 ^ k * pinMagnet X O (insert v I) v := by
  obtain ⟨w, hw, he⟩ := h
  exact (pinMagnet_outside X hd hw).trans (he _ fun _ _ hx hy ha ↦
    pinMagnet_step X _ hu hx hy ha)

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
theorem along_line (p : ℕ → V) (hp : ∀ n, G.Adj (p n) (p (n + 1)))
    (f : V → ℝ) (hs : ∀ x y, x ∉ O → y ∉ O → G.Adj x y → f y ≤ 3 * f x) (m : ℕ)
    (he : ∀ i ≤ m, p i ∉ O) : f (p m) ≤ 3 ^ m * f (p 0) := by
  induction m with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (hs _ _ (he _ (Nat.le_succ _)) (he _ le_rfl) (hp i)).trans
      (mul_le_mul_of_nonneg_left (ih fun j hj ↦ he j (by omega)) (by norm_num))

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)

theorem Domain.passage {L : ℕ} [NeZero L] [Fact (1 < L)] (t : Domain L) :
    ∃ (O I : Finset (TorusVertex L L)) (m : ℕ), O ∪ I = t.active ∧ Disjoint O I ∧
      m ≤ 2 * Nat.sqrt (t.size + 1) ∧ I.card ≤ m + 2 ∧ Passage (torusGraph L L) O I t.root m := by
  obtain ⟨w, hw⟩ := t.punctured
  obtain ⟨i, j, hi, hj, he⟩ := short_escape hw t.root
  let p := fun n : ℕ ↦ (t.root.1 + n, t.root.2)
  let q := fun n : ℕ ↦ (t.root.1 + i, t.root.2 + n)
  let F := (Finset.range (i + 1)).image p ∪ (Finset.range (j + 1)).image q
  let O := t.active \ F
  let I := t.active ∩ F
  have hi' : I ⊆ t.active := Finset.inter_subset_left
  have hc : (insert t.root t.active).card ≤ t.size + 1 := by
    rw [Finset.card_insert_of_notMem t.root_inactive]
    exact Nat.add_le_add_right t.card_le _
  have hd : Disjoint O I := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  refine ⟨O, I, i + j, ?_, hd, ?_, ?_, q j,
    Finset.notMem_mono (Finset.insert_subset_insert t.root hi') he, ?_⟩
  · ext
    simp [O, I]
    tauto
  · have hs := Nat.sqrt_le_sqrt hc
    omega
  · refine (Finset.card_le_card (show I ⊆ F from Finset.inter_subset_right)).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
        Finset.card_image_le).trans ?_))
    rw [Finset.card_range, Finset.card_range]
    omega
  intro f hs
  have hp : f (p i) ≤ 3 ^ i * f t.root := by
    have h := along_line p (G := torusGraph L L) (fun n ↦ by
      simpa only [p, Nat.cast_add, Nat.cast_one, ← add_assoc] using
        torusGraph_adj_right (t.root.1 + (n : ZMod L)) t.root.2) f hs i (fun n hn h ↦
          (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)))
    simpa [p] using h
  have hq := along_line q (G := torusGraph L L) (fun n ↦ by
    simpa only [q, Nat.cast_add, Nat.cast_one, ← add_assoc] using
      torusGraph_adj_up (t.root.1 + (i : ZMod L)) (t.root.2 + (n : ZMod L))) f hs j (fun n hn h ↦
        (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)))
  rw [show q 0 = p i by simp [p, q]] at hq
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left hp (by positivity))

end PEPSProofs.AmplitudeFinitePowers
